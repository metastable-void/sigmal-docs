//! Hosted driver for the checksum source fixture. All source checking works on borrowed input.
extern crate alloc;
#[path = "comment-scanner.rs"]
mod comments;
#[path = "reader-tokens.rs"]
mod reader_tokens;

use reader_tokens::{name, tokens, Checked, Diagnostic, Parser, Token};
use std::io::{self, Read};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ty {
    U8,
    U32,
    Bytes,
    Step,
    Action,
}

#[derive(Clone, Copy)]
enum Op {
    Widen,
    Add,
    Fold,
}

#[derive(Clone)]
enum Value {
    Type(Ty),
    M,
    Dictionary,
    Numeral(u32),
    Term(Ty, String),
    Function(Op, Vec<String>),
}

use Ty::{Action, Bytes, Step, U32, U8};
type Scope<'a> = Vec<(&'a str, Value)>;

fn inputs() -> Scope<'static> {
    vec![
        ("U8", Value::Type(U8)),
        ("U32", Value::Type(U32)),
        ("Bytes", Value::Type(Bytes)),
        ("M", Value::M),
        ("widen", Value::Function(Op::Widen, vec![])),
        ("wrapAdd", Value::Function(Op::Add, vec![])),
        ("bytes", Value::Dictionary),
    ]
}

impl Value {
    fn at(self, ty: Ty, site: Token<'_>) -> Checked<String> {
        match self {
            Self::Term(actual, term) if actual == ty => Ok(term),
            Self::Numeral(n) if ty == U32 => Ok(format!("{n}u32")),
            Self::Numeral(n) if ty == U8 && n <= 255 => Ok(format!("{n}u8")),
            _ => Err(site.error(format!("expected a value of type {ty:?}"))),
        }
    }

    fn apply(self, arg: Self, site: Token<'_>) -> Checked<Self> {
        if let Self::M = self {
            return match arg {
                Self::Type(U32) => Ok(Self::Type(Action)),
                _ => Err(site.error("this fixture uses M at U32")),
            };
        }
        let Self::Function(op, mut args) = self else {
            return Err(site.error("function expected"));
        };
        let domains: &[Ty] = match op {
            Op::Widen => &[U8],
            Op::Add => &[U32, U32],
            Op::Fold => &[Step, U32, Bytes],
        };
        args.push(arg.at(domains[args.len()], site)?);
        if args.len() < domains.len() {
            return Ok(Self::Function(op, args));
        }
        Ok(match op {
            Op::Widen => Self::Term(U32, format!("u32::from({})", args[0])),
            Op::Add => Self::Term(U32, format!("({}).wrapping_add({})", args[0], args[1])),
            Op::Fold => Self::Term(
                Action,
                format!(
                    "Fold {{ step: {}, seed: {}, input: {} }}",
                    args[0], args[1], args[2]
                ),
            ),
        })
    }
}

impl<'a> Parser<'a> {
    // The fixture exercises lexical scope with bare ASCII word names.
    fn word_name(&mut self) -> Checked<Token<'a>> {
        let key = self.identifier()?;
        if !key
            .text
            .starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
        {
            return Err(key.error("this fixture accepts word names only"));
        }
        Ok(key)
    }

    fn atom(&mut self, scope: &Scope<'a>) -> Checked<Value> {
        let site = self.current();
        let mut value = if self.eat("(") {
            let v = self.application(scope)?;
            self.expect(")")?;
            v
        } else if site.text.starts_with(|c: char| c.is_ascii_digit()) {
            Value::Numeral(self.whole(u32::MAX)?)
        } else {
            let key = self.word_name()?;
            scope
                .iter()
                .rev()
                .find(|(k, _)| *k == key.text)
                .ok_or_else(|| key.error(format!("unknown name {}", key.text)))?
                .1
                .clone()
        };
        while self.eat(".") {
            let key = self.word_name()?;
            if !matches!(value, Value::Dictionary) || key.text != "foldLeft" {
                return Err(key.error("unknown field on this value"));
            }
            value = Value::Function(Op::Fold, vec![]);
        }
        Ok(value)
    }

    fn application(&mut self, scope: &Scope<'a>) -> Checked<Value> {
        let mut f = self.atom(scope)?;
        loop {
            let site = self.current();
            if !name(site.text)
                && site.text != "("
                && !site.text.starts_with(|c: char| c.is_ascii_digit())
            {
                break;
            }
            f = f.apply(self.atom(scope)?, site)?;
        }
        Ok(f)
    }

    // This source fixture has a binary step and a unary export. Check each
    // annotation against its resolved interface role before generating Rust.
    fn lambda(&mut self, outer: &Scope<'a>, params: &[(Ty, &str)], result: Ty) -> Checked<String> {
        self.expect("\\")?;
        let mut scope = outer.clone();
        for &(ty, code) in params {
            self.expect("(")?;
            let key = self.word_name()?;
            self.expect(":")?;
            let site = self.current();
            if !matches!(self.application(&scope)?, Value::Type(t) if t == ty) {
                return Err(site.error(format!("expected parameter type {ty:?}")));
            }
            self.expect(")")?;
            scope.push((key.text, Value::Term(ty, code.into())));
        }
        self.expect("->")?;
        let annotation = self.current();
        if !matches!(self.application(&scope)?, Value::Type(t) if t == result) {
            return Err(annotation.error(format!("expected result type {result:?}")));
        }
        self.expect("=")?;
        let body = self.current();
        self.application(&scope)?.at(result, body)
    }
}

fn translate(source: &str, resolver_fields: Scope<'_>) -> Result<String, Diagnostic> {
    let mut fields = resolver_fields;
    let tokens = tokens(source)?;
    let mut p = Parser {
        rest: &tokens,
        end: source.len(),
    };
    let open_site = p.current();
    for (i, (key, _)) in fields.iter().enumerate() {
        if fields[..i].iter().any(|(earlier, _)| earlier == key) {
            return Err(open_site.error(format!("duplicate resolver field {key}")));
        }
    }
    for t in ["&", "{", "...", "}", "=", ".", "checksumInputs", ";"] {
        p.expect(t)?;
    }
    let key = p.word_name()?;
    if fields.iter().any(|(k, _)| *k == key.text) {
        return Err(key.error("duplicate binding"));
    }
    p.expect("=")?;
    let step = p.lambda(&fields, &[(U32, "acc"), (U8, "byte")], U32)?;
    p.expect(";")?;
    fields.push((key.text, Value::Term(Step, "step".into())));
    let action = p.lambda(&fields, &[(Bytes, "input")], Action)?;
    if !p.rest.is_empty() {
        return Err(p.current().error("unexpected trailing token"));
    }
    Ok(format!(
        "{}\nfn step(acc: u32, byte: u8) -> u32 {{ {step} }}\n\
        fn make<S>(input: Bytes<S>) -> Fold<S> {{ {action} }}\n",
        include_str!("checksum-handler.rs")
    ))
}

fn main() -> io::Result<()> {
    let mut source = String::new();
    io::stdin().read_to_string(&mut source)?;
    match translate(&source, inputs()) {
        Ok(code) => print!("{code}"),
        Err(e) => {
            eprintln!("bytes {:?}: {}", e.range, e.message);
            std::process::exit(1);
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    const SOURCE: &str = include_str!("checksum.sigmal");

    #[test]
    fn lexical_bindings_and_grouping() {
        let code = translate(SOURCE, inputs()).unwrap();
        let renamed = SOURCE.replace("acc", "state").replace("step", "reduce");
        assert_eq!(translate(&renamed, inputs()).unwrap(), code);
        let mut with_outer = inputs();
        with_outer.push(("acc", Value::Dictionary));
        assert_eq!(translate(SOURCE, with_outer).unwrap(), code);
        let commented = SOURCE.replace("widen byte", "widen::[[ different names ]]::byte");
        assert_eq!(translate(&commented, inputs()).unwrap(), code);
        for (from, to, diag) in [
            ("input", "bytes", "unknown field"),
            ("acc : U32", "acc : U8", "parameter type U32"),
            ("-> M U32", "-> U32", "result type Action"),
            ("(widen byte)", "widen byte", "value of type U32"),
            ("step 0 input", "step 4294967296 input", "numeral exceeds"),
            ("widen byte", "widen 256", "value of type U8"),
            ("widen byte", "widen acc", "value of type U8"),
        ] {
            let bad = SOURCE.replace(from, to);
            assert_ne!(SOURCE, bad);
            assert!(translate(&bad, inputs())
                .unwrap_err()
                .message
                .contains(diag));
        }
    }

    #[test]
    fn seed_accepts_whole_numerals_within_u32() {
        let seed = |n: &str| {
            let unit = SOURCE.replace("step 0 input", &format!("step {n} input"));
            translate(&unit, inputs())
        };
        assert_eq!(seed("0xfFfF_FfFf").unwrap(), seed("4_294_967_295").unwrap());
        assert_eq!(seed("0o12").unwrap(), seed("010").unwrap());
        assert_eq!(seed("0x1e").unwrap(), seed("30").unwrap());
        let error = |n| seed(n).unwrap_err().message;
        assert!(error("0x1_0000_0000").contains("exceeds 4294967295"));
        assert!(error("4294967296x").contains("malformed"));
        for decimal in ["1e3", "1E-2", "1.0"] {
            assert!(error(decimal).contains("only whole numerals"));
        }
    }

    #[test]
    fn uses_the_supplied_fields() {
        let mut missing = inputs();
        missing.retain(|(k, _)| *k != "widen");
        assert!(translate(SOURCE, missing)
            .unwrap_err()
            .message
            .contains("unknown name widen"));
        let mut duplicate = inputs();
        duplicate.push(("bytes", Value::Dictionary));
        assert!(translate(SOURCE, duplicate)
            .unwrap_err()
            .message
            .contains("duplicate resolver field"));
        let mut collision = inputs();
        collision.push(("step", Value::Dictionary));
        assert!(translate(SOURCE, collision)
            .unwrap_err()
            .message
            .contains("duplicate binding"));
        let mut changed = inputs();
        changed.iter_mut().find(|(k, _)| *k == "widen").unwrap().1 =
            Value::Function(Op::Add, vec![]);
        assert!(translate(SOURCE, changed)
            .unwrap_err()
            .message
            .contains("value of type U32"));
    }
}
