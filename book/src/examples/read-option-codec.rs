//! Hosted driver for the two-byte option source fixture. It normalizes the unit,
//! checks each motive-annotated match arm against its claim, and prints Rust for
//! the exported `encode` and `decode`. Pass `--opaque` to keep `sameByte` stuck.
// shortcut: no general type checker (rustc types the translation) and one binder
// per pattern; replace this reader with the reference frontend when it exists.
extern crate alloc;
#[path = "comment-scanner.rs"]
mod comments;
#[path = "reader-tokens.rs"]
mod reader_tokens;

use reader_tokens::{tokens, Checked, Parser, Token};
use std::collections::BTreeSet;
use std::io::{self, Read};
use std::rc::Rc;

#[derive(Clone, Debug, PartialEq)]
enum Expr {
    Var(String),
    Num(u32),
    Universe,
    App(Box<Expr>, Box<Expr>),
    Proj(Box<Expr>, String),
    Lam(Rc<Lambda>),
    Match(Box<Expr>, Option<Box<Expr>>, Vec<(String, Vec<String>, Expr)>),
    Record(bool, Vec<(String, Expr)>), // true for a record type
}

#[derive(Debug, PartialEq)]
struct Lambda {
    params: Vec<(String, Expr)>,
    body: Expr,
}

type Env = Vec<(String, Value)>;
type Run<T> = Result<T, String>;

#[derive(Clone, Debug, PartialEq)]
enum Value {
    Neutral(String),
    Num(u32),
    Universe,
    Family(&'static str, Vec<Value>),
    Ctor(&'static str, &'static str, Vec<Value>),
    Record(bool, Vec<(String, Value)>),
    Closure(Rc<Lambda>, Env, Vec<Value>),
    SameByte(Vec<Value>),
    Proj(Box<Value>, String),
    Match(Box<Value>, Vec<(&'static str, Vec<String>, Value)>),
}

/// Family name, type-parameter count, and each constructor with its field count.
const FAMILIES: [(&str, usize, &[(&str, usize)]); 4] = [
    ("Option", 1, &[("None", 0), ("Some", 1)]),
    ("Result", 2, &[("Ok", 1), ("Err", 1)]),
    ("Eq", 2, &[("Refl", 0)]),
    ("Bool", 0, &[("True", 0), ("False", 0)]),
];

fn word(t: &str) -> bool {
    t.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') && t != "_"
}

impl<'a> Parser<'a> {
    fn word(&mut self) -> Checked<Token<'a>> {
        let t = self.identifier()?;
        if word(t.text) { Ok(t) } else { Err(t.error("word name expected")) }
    }

    fn fields(&mut self, is_type: bool) -> Checked<Expr> {
        let mut out = Vec::new();
        while !self.eat("}") {
            let key = self.word()?;
            self.expect(if is_type { ":" } else { "=" })?;
            out.push((key.text.to_string(), self.expr()?));
            self.expect(";")?;
        }
        Ok(Expr::Record(is_type, out))
    }

    fn atom(&mut self) -> Checked<Expr> {
        let site = self.current();
        let mut e = if self.eat("(") {
            let e = self.expr()?;
            self.expect(")")?;
            e
        } else if self.eat("$") {
            for t in ["{", "0", "}"] {
                self.expect(t)?;
            }
            Expr::Universe
        } else if self.eat("&") {
            self.expect("{")?;
            let is_type = self.rest.get(1).is_some_and(|t| t.text == ":");
            self.fields(is_type)?
        } else if site.text.starts_with(|c: char| c.is_ascii_digit()) {
            self.eat(site.text);
            Expr::Num(site.text.parse().map_err(|_| site.error("decimal numeral below 2^32 expected"))?)
        } else {
            Expr::Var(self.word()?.text.into())
        };
        while self.eat(".") {
            e = Expr::Proj(Box::new(e), self.word()?.text.into());
        }
        Ok(e)
    }

    fn application(&mut self) -> Checked<Expr> {
        let mut f = self.atom()?;
        while matches!(self.peek(), "(" | "$" | "&") || word(self.peek()) || self.peek().starts_with(|c: char| c.is_ascii_digit()) {
            f = Expr::App(Box::new(f), Box::new(self.atom()?));
        }
        Ok(f)
    }

    fn expr(&mut self) -> Checked<Expr> {
        if self.eat("\\") {
            let mut params = Vec::new();
            while self.eat("(") {
                let name = self.word()?;
                self.expect(":")?;
                params.push((name.text.to_string(), self.application()?));
                self.expect(")")?;
            }
            self.expect("->")?;
            self.application()?; // The result annotation is checked by rustc or by the arm claims.
            self.expect("=")?;
            return Ok(Expr::Lam(Rc::new(Lambda { params, body: self.expr()? })));
        }
        if !self.eat("^") {
            return self.application();
        }
        let scrutinee = self.atom()?;
        let motive = if self.eat(":") { Some(Box::new(self.atom()?)) } else { None };
        self.expect("{")?;
        let mut arms: Vec<(String, Vec<String>, Expr)> = Vec::new();
        let open = self.current();
        while !self.eat("}") {
            let ctor = self.word()?;
            if arms.iter().any(|a| a.0 == ctor.text) {
                return Err(ctor.error("duplicate arm"));
            }
            let mut binders = Vec::new();
            if self.eat("(") {
                binders.push(self.word()?.text.to_string());
                self.expect(")")?;
            }
            self.expect("=>")?;
            arms.push((ctor.text.into(), binders, self.expr()?));
            self.expect(";")?;
        }
        // Coverage: the arms name every constructor of exactly one family.
        let covered = FAMILIES.iter().any(|(_, _, ctors)| {
            ctors.len() == arms.len() && ctors.iter().all(|(c, n)| arms.iter().any(|a| a.0 == *c && a.1.len() == *n))
        });
        if !covered {
            return Err(open.error("arms do not cover one family"));
        }
        Ok(Expr::Match(Box::new(scrutinee), motive, arms))
    }
}

struct Machine {
    opaque: bool,
    fresh: u32,
    types: Vec<(String, Value)>, // the declared type of each neutral parameter
    records: BTreeSet<Vec<String>>,
}

fn family_of(arms: &[(impl AsRef<str>, Vec<String>, impl Sized)]) -> &'static (&'static str, usize, &'static [(&'static str, usize)]) {
    FAMILIES.iter().find(|(_, _, ctors)| ctors.len() == arms.len() && ctors.iter().all(|(c, _)| arms.iter().any(|a| a.0.as_ref() == *c))).unwrap()
}

impl Machine {
    fn neutral(&mut self, name: &str) -> Value {
        self.fresh += 1;
        Value::Neutral(format!("{name}_{}", self.fresh))
    }

    fn apply(&mut self, f: Value, a: Value) -> Run<Value> {
        Ok(match f {
            Value::Closure(lambda, mut env, mut args) => {
                args.push(a);
                if args.len() < lambda.params.len() {
                    return Ok(Value::Closure(lambda, env, args));
                }
                env.extend(lambda.params.iter().map(|p| p.0.clone()).zip(args));
                self.eval(&lambda.body, &env)?
            }
            Value::Family(name, mut args) => {
                args.push(a);
                Value::Family(name, args)
            }
            Value::Ctor(family, ctor, mut args) => {
                args.push(a);
                Value::Ctor(family, ctor, args)
            }
            Value::SameByte(mut args) => {
                args.push(a);
                match args[..] {
                    [Value::Num(x), Value::Num(y)] if !self.opaque => Value::Ctor("Bool", if x == y { "True" } else { "False" }, vec![]),
                    _ => Value::SameByte(args),
                }
            }
            other => return Err(format!("{other:?} is not a function")),
        })
    }

    fn eval(&mut self, e: &Expr, env: &Env) -> Run<Value> {
        Ok(match e {
            Expr::Var(name) => env.iter().rev().find(|b| b.0 == *name).ok_or(format!("unknown name {name}"))?.1.clone(),
            Expr::Num(n) => Value::Num(*n),
            Expr::Universe => Value::Universe,
            Expr::App(f, a) => {
                let (f, a) = (self.eval(f, env)?, self.eval(a, env)?);
                self.apply(f, a)?
            }
            Expr::Lam(lambda) => Value::Closure(lambda.clone(), env.clone(), vec![]),
            Expr::Record(is_type, fields) => {
                // Each field is in scope for the initializers after it.
                let (mut scope, mut out) = (env.clone(), Vec::new());
                for (key, e) in fields {
                    let v = self.eval(e, &scope)?;
                    if !is_type {
                        scope.push((key.clone(), v.clone()));
                    }
                    out.push((key.clone(), v));
                }
                out.sort_by(|a, b| a.0.cmp(&b.0));
                if out.windows(2).any(|w| w[0].0 == w[1].0) {
                    return Err("duplicate record key".into());
                }
                Value::Record(*is_type, out)
            }
            Expr::Proj(e, key) => match self.eval(e, env)? {
                Value::Record(false, fields) => fields.into_iter().find(|f| f.0 == *key).ok_or(format!("no field {key}"))?.1,
                Value::Family(name, args) if args.is_empty() => {
                    let family = FAMILIES.iter().find(|f| f.0 == name).unwrap();
                    let ctor = family.2.iter().find(|c| c.0 == key).ok_or(format!("{name} has no constructor {key}"))?;
                    Value::Ctor(family.0, ctor.0, vec![])
                }
                Value::Neutral(n) => {
                    let declared = self.types.iter().find(|t| t.0 == n);
                    let Some((_, Value::Record(true, fields))) = declared else { return Err(format!("{n} is not a record")) };
                    if !fields.iter().any(|f| f.0 == *key) {
                        return Err(format!("no field {key}"));
                    }
                    Value::Proj(Box::new(Value::Neutral(n)), key.clone())
                }
                v @ (Value::Match(..) | Value::Proj(..)) => Value::Proj(Box::new(v), key.clone()),
                other => return Err(format!("cannot project {key} from {other:?}")),
            },
            Expr::Match(scrutinee, motive, arms) => {
                let value = self.eval(scrutinee, env)?;
                if let Value::Ctor(family, ctor, args) = &value {
                    if family_of(arms).0 != *family {
                        return Err(format!("arms do not match family {family}"));
                    }
                    let arm = arms.iter().find(|a| a.0 == *ctor).unwrap();
                    let mut scope = env.clone();
                    scope.extend(arm.1.iter().cloned().zip(args[args.len() - arm.1.len()..].iter().cloned()));
                    return self.eval(&arm.2, &scope);
                }
                let family = family_of(arms);
                let mut stuck = Vec::new();
                for (ctor, binders, body) in arms {
                    let ctor = family.2.iter().find(|c| c.0 == ctor).unwrap().0;
                    let fresh: Vec<Value> = binders.iter().map(|b| self.neutral(b)).collect();
                    let mut scope = env.clone();
                    scope.extend(binders.iter().cloned().zip(fresh.iter().cloned()));
                    let names = fresh.iter().map(|v| match v { Value::Neutral(n) => n.clone(), _ => unreachable!() }).collect();
                    let result = self.eval(body, &scope)?;
                    if let Some(motive) = motive {
                        // Refine the scrutinee to this constructor and check the arm at its claim.
                        let Value::Neutral(var) = &value else { return Err("a motive needs a variable scrutinee".into()) };
                        let Some((_, Value::Family(declared, targs))) = self.types.iter().find(|t| t.0 == *var).cloned() else {
                            return Err(format!("{var} has no declared family"));
                        };
                        if declared != family.0 {
                            return Err(format!("arms do not match family {declared}"));
                        }
                        let mut args = targs;
                        args.extend(fresh);
                        let motive = self.eval(motive, env)?;
                        let claim = self.apply(motive, Value::Ctor(family.0, ctor, args))?;
                        let Value::Family("Eq", sides) = &claim else { return Err("the claim is not an equality".into()) };
                        let proof = Value::Ctor("Eq", "Refl", vec![sides[0].clone(), sides[1].clone()]);
                        if sides[1] != sides[2] || result != proof {
                            return Err(format!("arm {ctor} does not prove its claim"));
                        }
                    }
                    stuck.push((ctor, names, result));
                }
                Value::Match(Box::new(value), stuck)
            }
        })
    }

    /// Runs a definition's body with a fresh neutral value for each parameter.
    fn open(&mut self, lambda: &Lambda, env: &Env) -> Run<(Vec<(String, Value)>, Value)> {
        let (mut scope, mut params) = (env.clone(), Vec::new());
        for (name, annotation) in &lambda.params {
            let ty = self.eval(annotation, &scope)?;
            let Value::Neutral(fresh) = self.neutral(name) else { unreachable!() };
            self.types.push((fresh.clone(), ty.clone()));
            scope.push((name.clone(), Value::Neutral(fresh.clone())));
            params.push((fresh, ty));
        }
        Ok((params, self.eval(&lambda.body, &scope)?))
    }

    fn rust(&mut self, v: &Value) -> Run<String> {
        let list = |m: &mut Self, vs: &[Value]| vs.iter().map(|v| m.rust(v)).collect::<Run<Vec<_>>>().map(|v| v.join(", "));
        Ok(match v {
            Value::Neutral(n) => match n.as_str() {
                "U8" => "u8".into(),
                "Unit" | "unit" => "()".into(),
                _ => n.clone(),
            },
            Value::Num(n) => n.to_string(),
            Value::Family(name @ ("Option" | "Result"), args) => format!("{name}<{}>", list(self, args)?),
            Value::Ctor("Bool", ctor, _) => ctor.to_lowercase(),
            Value::Ctor(family, ctor, args) => {
                let params = FAMILIES.iter().find(|f| f.0 == *family).unwrap().1;
                match &args[params.min(args.len())..] {
                    [] => ctor.to_string(),
                    fields => format!("{ctor}({})", list(self, fields)?),
                }
            }
            Value::Record(is_type, fields) => {
                let keys: Vec<String> = fields.iter().map(|f| f.0.clone()).collect();
                let name = format!("R_{}", keys.join("_"));
                self.records.insert(keys);
                let mut parts = Vec::new();
                for (key, v) in fields {
                    parts.push(if *is_type { self.rust(v)? } else { format!("{key}: {}", self.rust(v)?) });
                }
                if *is_type { format!("{name}<{}>", parts.join(", ")) } else { format!("{name} {{ {} }}", parts.join(", ")) }
            }
            Value::SameByte(args) if args.len() == 2 => format!("u8::eq(&{}, &{})", self.rust(&args[0])?, self.rust(&args[1])?),
            Value::Proj(v, key) => format!("{}.{key}", self.rust(v)?),
            Value::Match(scrutinee, arms) => {
                let mut out = format!("match {} {{ ", self.rust(scrutinee)?);
                for (ctor, binders, body) in arms {
                    let pattern = match (*ctor, binders.as_slice()) {
                        ("True" | "False", _) => ctor.to_lowercase(),
                        (_, []) => ctor.to_string(),
                        (_, names) => format!("{ctor}({})", names.join(", ")),
                    };
                    out += &format!("{pattern} => {}, ", self.rust(body)?);
                }
                out + "}"
            }
            other => return Err(format!("no runtime form for {other:?}")),
        })
    }
}

const ADAPTER: &str = r#"
/// # Safety
/// At length two, the caller must lend two readable, initialized bytes for the call.
#[no_mangle]
pub unsafe extern "C" fn decode_option(input: *const u8, len: usize) -> u32 {
    if len != 2 {
        return 258;
    }
    let (tag, payload) = unsafe { (input.read(), input.add(1).read()) };
    match decode(R_payload_tag { payload, tag }) {
        Ok(None) => 256,
        Ok(Some(byte)) => u32::from(byte),
        Err(()) => 257,
    }
}

/// # Safety
/// For values through 256, the caller must lend two writable bytes for the call.
#[no_mangle]
pub unsafe extern "C" fn encode_option(value: u32, out: *mut u8) -> u32 {
    let wire = match value {
        0..=255 => encode(Some(value as u8)),
        256 => encode(None),
        _ => return 0,
    };
    unsafe {
        out.write(wire.tag);
        out.add(1).write(wire.payload);
    }
    2
}
"#;

fn translate(source: &str, opaque: bool) -> Result<String, String> {
    let located = |e: reader_tokens::Diagnostic| format!("bytes {:?}: {}", e.range, e.message);
    let tokens = tokens(source).map_err(located)?;
    let mut p = Parser { rest: &tokens, end: source.len() };
    for t in ["&", "{", "...", "}", "=", ".", "wireInputs", ";"] {
        p.expect(t).map_err(located)?;
    }
    let mut env: Env = ["U8", "Unit", "unit"].map(|n| (n.to_string(), Value::Neutral(n.into()))).into();
    env.extend(["Option", "Result", "Eq"].map(|n| (n.to_string(), Value::Family(n, vec![]))));
    env.push(("sameByte".into(), Value::SameByte(vec![])));
    let mut m = Machine { opaque, fresh: 0, types: vec![], records: BTreeSet::new() };
    let mut functions = Vec::new();
    while p.rest.get(1).is_some_and(|t| t.text == "=") {
        let name = p.word().map_err(located)?;
        if env.iter().any(|b| b.0 == name.text) {
            return Err(located(name.error("duplicate binding")));
        }
        p.expect("=").map_err(located)?;
        let e = p.expr().map_err(located)?;
        p.expect(";").map_err(located)?;
        if let Expr::Lam(lambda) = &e {
            let (params, body) = m.open(lambda, &env).map_err(|e| format!("{}: {e}", name.text))?;
            functions.push((name.text, params, body));
        }
        let v = m.eval(&e, &env).map_err(|e| format!("{}: {e}", name.text))?;
        env.push((name.text.into(), v));
    }
    let Expr::Record(false, exports) = p.expr().map_err(located)? else { return Err("the unit must return a record".into()) };
    if !p.rest.is_empty() {
        return Err(located(p.current().error("unexpected trailing token")));
    }
    let mut code = String::new();
    // The adapter fixes each export's result type, so rustc checks the bodies against it.
    // The proof has no runtime form. Its arms were checked when its definition was read.
    for (key, result) in [("encode", "R_payload_tag<u8, u8>"), ("decode", "Result<Option<u8>, ()>"), ("roundTrip", "")] {
        let Some((_, Expr::Var(def))) = exports.iter().find(|f| f.0 == key) else { return Err(format!("missing export {key}")) };
        let (_, params, body) = functions.iter().find(|f| f.0 == def).ok_or(format!("{def} is not a function"))?;
        if result.is_empty() {
            continue;
        }
        let mut signature = Vec::new();
        for (name, ty) in params {
            signature.push(format!("{name}: {}", m.rust(ty)?));
        }
        code += &format!("fn {key}({}) -> {result} {{ {} }}\n", signature.join(", "), m.rust(body)?);
    }
    let mut records = String::new();
    for keys in &m.records {
        let params: Vec<String> = (0..keys.len()).map(|i| format!("T{i}")).collect();
        let fields: Vec<String> = keys.iter().zip(&params).map(|(k, t)| format!("{k}: {t}")).collect();
        records += &format!("#[allow(non_camel_case_types)]\nstruct R_{}<{}> {{ {} }}\n", keys.join("_"), params.join(", "), fields.join(", "));
    }
    Ok(format!("#![no_std]\n{records}{code}{ADAPTER}"))
}

fn main() -> io::Result<()> {
    let mut source = String::new();
    io::stdin().read_to_string(&mut source)?;
    match translate(&source, std::env::args().any(|a| a == "--opaque")) {
        Ok(code) => print!("{code}"),
        Err(e) => {
            eprintln!("{e}");
            std::process::exit(1);
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    const SOURCE: &str = include_str!("option-codec.sigmal");

    fn changed(from: &str, to: &str) -> Result<String, String> {
        let source = SOURCE.replacen(from, to, 1);
        assert_ne!(source, SOURCE);
        translate(&source, false)
    }

    #[test]
    fn the_proof_follows_the_transparent_comparison() {
        let code = translate(SOURCE, false).unwrap();
        assert!(code.contains("fn encode(") && code.contains("fn decode("));
        assert!(translate(SOURCE, true).unwrap_err().contains("roundTrip: arm None does not prove its claim"));
    }

    #[test]
    fn changed_units() {
        // A decoder that accepts padding after tag zero still round-trips every encoded value.
        assert!(changed("False => invalid;", "False => ok none;").is_ok());
        for (from, to, message) in [
            ("tag = 1;", "tag = 2;", "arm Some does not prove"),
            ("True => ok (some w.payload);", "True => ok none;", "arm Some does not prove"),
            ("Some(b) => Eq.Refl Out (ok (some b));", "Some(b) => Eq.Refl Out (ok none);", "arm Some does not prove"),
            ("None => Eq.Refl Out (ok none);", "None => Eq.Refl MaybeByte none;", "arm None does not prove"),
            ("    None => Eq.Refl Out (ok none);\n", "", "arms do not cover one family"),
            ("^ x : Law {", "^ (encode x) : Law {", "needs a variable scrutinee"),
            ("sameByte w.tag 1", "sameByte w.kind 1", "no field kind"),
        ] {
            let error = changed(from, to).unwrap_err();
            assert!(error.contains(message), "{from}: {error}");
        }
    }
}
