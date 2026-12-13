#![cfg_attr(identity_reader_no_std, no_std)]

extern crate alloc;

#[path = "comment-scanner.rs"]
mod comments;
#[path = "reader-tokens.rs"]
mod reader_tokens;
pub use reader_tokens::Diagnostic;
use reader_tokens::{name, tokens, Checked, Parser, Token};

use alloc::boxed::Box;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::ffi::c_void;

#[derive(Clone)]
enum Slot {
    Local(String),
    Family(String),
    Constructor { owner: usize, key: String },
    Anonymous,
}

fn variable(scope: &[Slot], root: Token<'_>, key: Option<Token<'_>>) -> Checked<String> {
    let head = scope
        .iter()
        .rposition(|s| match s {
            Slot::Local(n) | Slot::Family(n) => n == root.text,
            _ => false,
        })
        .ok_or_else(|| root.error(format!("unknown name {}", root.text)))?;
    let slot = if let Some(key) = key {
        scope
            .iter()
            .rposition(|s| {
                matches!(s,
                    Slot::Constructor { owner, key: k } if *owner == head && k == key.text
                )
            })
            .ok_or_else(|| {
                key.error(format!(
                    "no constructor {}.{} in this scope",
                    root.text, key.text
                ))
            })?
    } else {
        head
    };
    Ok(format!("(var {})", scope.len() - 1 - slot))
}

// Constructor keys are bare ASCII names in this reader. Their alphabets exclude
// the string delimiter and backslash in the Agda output.
fn list(items: &[String]) -> String {
    if items.is_empty() {
        "[]".into()
    } else {
        format!("({} ∷ [])", items.join(" ∷ "))
    }
}

fn header(domains: &[String], result: String) -> String {
    domains
        .iter()
        .rev()
        .fold(format!("(result {result})"), |h, a| {
            format!("(bind {a} {h})")
        })
}

// Preserve an outer product through parentheses. In a constructor signature
// its binders are stored fields. In a field's domain it is one function type.
enum Expr {
    Term(String),
    Product(String, Box<Expr>),
}

impl Expr {
    fn term(self) -> String {
        match self {
            Self::Term(t) => t,
            Self::Product(domain, result) => format!("(Pi {domain} {})", result.term()),
        }
    }

    fn constructor_header(self) -> String {
        match self {
            Self::Term(t) => format!("(result {t})"),
            Self::Product(domain, result) => {
                format!("(bind {domain} {})", result.constructor_header())
            }
        }
    }
}

// The replay context supplies the profile constructor outside all source bindings.
fn profile_unit(scope: &[Slot]) -> String {
    format!("(profileUnit {})", scope.len())
}

impl<'a> Parser<'a> {
    fn brace_form(&self, prefix: &str) -> bool {
        self.peek() == prefix && self.rest.get(1).is_some_and(|t| t.text == "{")
    }

    fn application(&mut self, scope: &[Slot]) -> Checked<Expr> {
        let mut term: Option<Expr> = None;
        loop {
            let arg = if self.eat("(") {
                let t = self.expr(scope)?;
                self.expect(")")?;
                t
            } else if self.eat("{") {
                self.expect("}")?;
                Expr::Term(profile_unit(scope))
            } else if self.brace_form("$") {
                self.expect("$")?;
                self.expect("{")?;
                self.integer(0)?;
                self.expect("}")?;
                Expr::Term("(U 0)".into())
            } else if self.brace_form("&") || self.brace_form("#") || self.brace_form("@") {
                return Err(self.current().error("unsupported brace form in an operand"));
            } else if name(self.peek()) && !matches!(self.peek(), "^" | "&@" | "#@") {
                let root = self.identifier()?;
                let key = if self.eat(".") {
                    if self.brace_form("@") {
                        return Err(self.current().error("expected a bare constructor key"));
                    }
                    Some(self.identifier()?)
                } else {
                    None
                };
                Expr::Term(variable(scope, root, key)?)
            } else {
                break;
            };
            term = Some(match term {
                None => arg,
                Some(f) => Expr::Term(format!("(App {} {})", f.term(), arg.term())),
            });
        }
        term.ok_or_else(|| {
            self.current()
                .error(format!("expected a term, found {:?}", self.peek()))
        })
    }

    fn expr(&mut self, scope: &[Slot]) -> Checked<Expr> {
        if self.eat("\\") {
            let mut inner = scope.to_vec();
            let domains = self.binders(&mut inner)?;
            self.expect("->")?;
            let result = self.expr(&inner)?;
            return Ok(domains
                .into_iter()
                .rev()
                .fold(result, |rest, domain| Expr::Product(domain, Box::new(rest))));
        }
        let domain = self.application(scope)?;
        if !self.eat("->") {
            return Ok(domain);
        }
        let mut inner = scope.to_vec();
        inner.push(Slot::Anonymous);
        Ok(Expr::Product(domain.term(), Box::new(self.expr(&inner)?)))
    }

    fn binders(&mut self, scope: &mut Vec<Slot>) -> Checked<Vec<String>> {
        let mut domains = Vec::new();
        loop {
            self.expect("(")?;
            let binding = if self.eat("_") {
                Slot::Anonymous
            } else {
                Slot::Local(self.identifier()?.text.into())
            };
            self.expect(":")?;
            domains.push(self.expr(scope)?.term());
            self.expect(")")?;
            scope.push(binding);
            if self.peek() != "(" {
                return Ok(domains);
            }
        }
    }

    fn lambda_header(&mut self, scope: &mut Vec<Slot>) -> Checked<String> {
        let domains = self.binders(scope)?;
        self.expect("->")?;
        let result = self.expr(scope)?.term();
        self.expect("=")?;
        Ok(header(&domains, result))
    }

    fn constructor(&mut self, scope: &[Slot], header_arity: usize) -> Checked<String> {
        if self.eat(":") {
            return Ok(self.expr(scope)?.constructor_header());
        }
        let fields = if self.peek() == "(" {
            self.binders(&mut scope.to_vec())?
        } else {
            Vec::new()
        };
        // The implicit result uses self and the original header variables.
        // Each stored field pushes those slots one position farther away.
        let self_slot = fields.len() + header_arity;
        let mut result = format!("(var {self_slot})");
        for i in (fields.len()..self_slot).rev() {
            result = format!("(App {result} (var {i}))");
        }
        Ok(header(&fields, result))
    }

    fn family(
        &mut self,
        key: &str,
        scope: &mut Vec<Slot>,
        mut inner: Vec<Slot>,
        h: &str,
    ) -> Checked<String> {
        let owner = scope.len();
        // The family is in scope in constructor signatures, outside the header binders.
        inner.insert(owner, Slot::Family(key.into()));
        let header_arity = inner.len() - owner - 1;
        let mut ctors = Vec::new();
        let mut keys = Vec::new();
        self.expect("{")?;
        while !self.eat("}") {
            let k = self.identifier()?;
            if keys.contains(&k.text) {
                return Err(k.error(format!("duplicate constructor {key}.{}", k.text)));
            }
            let signature = self.constructor(&inner, header_arity)?;
            self.expect(";")?;
            ctors.push(format!("(keyed \"{}\" {signature})", k.text));
            keys.push(k.text);
        }
        scope.push(Slot::Family(key.into()));
        scope.extend(keys.into_iter().map(|key| Slot::Constructor {
            owner,
            key: key.into(),
        }));
        Ok(format!("(decl {h} {})", list(&ctors)))
    }

    fn unit(&mut self) -> Checked<String> {
        let mut scope = Vec::new();
        let mut families = Vec::new();
        let mut lets = Vec::new();
        while name(self.peek()) && matches!(self.rest.get(1).map(|t| t.text), Some(":" | "=")) {
            let key = self.identifier()?;
            if scope
                .iter()
                .any(|slot| matches!(slot, Slot::Local(n) | Slot::Family(n) if n == key.text))
            {
                return Err(key.error(format!("duplicate unit binding {}", key.text)));
            }
            let typed = self.eat(":");
            let local = if typed {
                let ty = self.expr(&scope)?.term();
                self.expect("=")?;
                Some((ty, self.expr(&scope)?.term()))
            } else {
                self.expect("=")?;
                let mut inner = scope.clone();
                let lambda = self.eat("\\");
                let h = if lambda {
                    self.lambda_header(&mut inner)?
                } else {
                    "(result (U 0))".into()
                };
                if self.brace_form("#") {
                    self.expect("#")?;
                    if !lets.is_empty() {
                        return Err(
                            key.error("this fixture needs families before local definitions")
                        );
                    }
                    families.push(self.family(key.text, &mut scope, inner, &h)?);
                    None
                } else if lambda {
                    let value = self.expr(&inner)?.term();
                    Some((
                        format!("(signature {h})"),
                        format!("(abstraction {h} {value})"),
                    ))
                } else {
                    return Err(key.error("this fixture needs a lambda or an annotated value"));
                }
            };
            if let Some(definition) = local {
                lets.push(definition);
                scope.push(Slot::Local(key.text.into()));
            }
            self.expect(";")?;
        }
        let mut body = if self.rest.is_empty() {
            profile_unit(&scope)
        } else {
            self.expr(&scope)?.term()
        };
        if !self.rest.is_empty() {
            return Err(self
                .current()
                .error(format!("unexpected trailing token {:?}", self.peek())));
        }
        for (ty, value) in lets.into_iter().rev() {
            body = format!("(Let {ty} {value} {body})");
        }
        Ok(format!("reading {} {body}", list(&families)))
    }
}

pub fn read(input: &[u8]) -> Result<String, Diagnostic> {
    let source = core::str::from_utf8(input).map_err(|error| {
        let start = error.valid_up_to();
        let end = error.error_len().map_or(input.len(), |n| start + n);
        Diagnostic {
            range: start..end,
            message: "invalid UTF-8".into(),
        }
    })?;
    let tokens = tokens(source)?;
    Parser {
        rest: &tokens,
        end: input.len(),
    }
    .unit()
}

/// Calls one receiver with the parsed term or a source diagnostic.
///
/// # Safety
/// For positive `len`, lend `len` initialized bytes in one allocation, within
/// Rust's slice size limit, and keep them unchanged until the call returns.
/// Both callbacks must accept `context`, return normally, and copy any output
/// bytes they need to keep. The host can carry the unit and revision in `context`.
#[no_mangle]
pub unsafe extern "C" fn fixture_read_identity(
    input: *const u8,
    len: usize,
    context: *mut c_void,
    value: unsafe extern "C" fn(*mut c_void, *const u8, usize),
    diagnostic: unsafe extern "C" fn(*mut c_void, usize, usize, *const u8, usize),
) -> i32 {
    let bytes = if len == 0 {
        &[]
    } else {
        // The caller lends one initialized, readable allocation for this call.
        unsafe { core::slice::from_raw_parts(input, len) }
    };
    match read(bytes) {
        Ok(term) => {
            unsafe { value(context, term.as_ptr(), term.len()) };
            0
        }
        Err(error) => {
            unsafe {
                diagnostic(
                    context,
                    error.range.start,
                    error.range.end,
                    error.message.as_ptr(),
                    error.message.len(),
                )
            };
            1
        }
    }
}

#[cfg(test)]
mod constructor_tests {
    use super::*;

    #[test]
    fn numeral_boundaries() {
        for (s, expected) in [
            ("-1.25E-2", &["-", "1.25E-2"][..]),
            ("1e+1_0", &["1e+1_0"]),
            ("1.0.1", &["1.0", ".", "1"]),
            ("x.0.1", &["x", ".", "0.1"]),
            ("1e3.5", &["1e3", ".", "5"]),
            ("1.e3", &["1", ".", "e3"]),
            ("1...3", &["1", "...", "3"]),
            ("1.size", &["1", ".", "size"]),
            ("1._0", &["1", ".", "_0"]),
            ("1 . 0", &["1", ".", "0"]),
            ("0x1.0", &["0x1", ".", "0"]),
            ("0x1e+3", &["0x1e", "+", "3"]),
            ("42::[]::ms", &["42", "ms"]),
        ] {
            let spellings: Vec<_> = tokens(s).unwrap().iter().map(|t| t.text).collect();
            assert_eq!(spellings, expected);
        }
        for bad in [
            "0b", "0b102", "0X10", "0xfacez", "1__0", "1_", "0x_ff", "0b1_2", "1e", "1e+", "1e_3",
            "1e+x", "1e2ms", "1.0_", "1.2E-3z", "42ms",
        ] {
            let error = tokens(&format!("f {bad};")).unwrap_err();
            assert_eq!(error.range, 2..2 + bad.len(), "{bad}");
        }
        for (s, bad) in [("1e--3", "1e-"), ("1__0.5", "1__0"), ("0b1e+3", "0b1e")] {
            assert_eq!(tokens(s).unwrap_err().range, 0..bad.len(), "{s}");
        }
    }

    #[test]
    fn universe_zero_uses_the_value_of_the_numeral() {
        let unit = include_str!("closed-identity.sigmal");
        let annotated = |n: &str| read(unit.replace("{ 0 }", &format!("{{ {n} }}")).as_bytes());
        assert_eq!(annotated("0x0_0").unwrap(), read(unit.as_bytes()).unwrap());
        assert_eq!(
            annotated("0.0e+1000").unwrap(),
            read(unit.as_bytes()).unwrap()
        );
        for nonzero in [
            "1e-1000",
            "0b1",
            "0x100",
            "4294967296",
            "18446744073709551616",
        ] {
            assert!(annotated(nonzero).is_err());
        }
        for bad in ["0o", "0x_0", "0__0", "0_", "00ms", "0b2", "0X0"] {
            let error = annotated(bad).unwrap_err();
            let start = unit.find("{ 0 }").unwrap() + 2;
            assert_eq!(error.range, start..start + bad.len());
        }
    }

    #[test]
    fn implicit_result_preserves_self_and_header_order() {
        // At the result the nearest slots are _, D (field), x (field),
        // y (header), x (header), D (self). Neither shadowing name is looked up again.
        let input = br"D = \ (x : $ { 0 }) (y : $ { 0 }) -> $ { 0 } = #{
            Make(x : x)(D : y)(_ : y -> y);
            Empty;
        }; D.Make";
        let parsed = read(input).unwrap();
        assert!(parsed.contains("(result (App (App (var 5) (var 4)) (var 3)))"));
        assert!(parsed.contains("(keyed \"Empty\" (result (App (App (var 2) (var 1)) (var 0))))"));
    }

    #[test]
    fn constructor_domains_see_the_fields_to_their_left() {
        let mut scope = vec![Slot::Local("A".into()), Slot::Local("F".into())];
        let input = "(x : A)(y : F x)";
        let ts = tokens(input).unwrap();
        let mut parser = Parser {
            rest: &ts,
            end: input.len(),
        };
        assert_eq!(
            parser.binders(&mut scope).unwrap(),
            ["(var 1)", "(App (var 1) (var 0))"]
        );
        assert!(parser.rest.is_empty());
    }

    #[test]
    fn grouped_products_keep_the_constructor_field_boundary() {
        let prefix = "U = #{ Z; }; ";
        let cases = [
            r"D = #{ K(f : U -> U)(x : U); }; D.K",
            r"D = #{ K : ((U -> U) -> U -> D); }; D.K",
            r"D = #{ K : (\ (f : U -> U) -> (U -> D)); }; D.K",
        ];
        let readings = cases.map(|s| read(format!("{prefix}{s}").as_bytes()).unwrap());
        assert_eq!(readings[0], readings[1]);
        assert_eq!(readings[0], readings[2]);
        assert!(readings[0].contains("(bind (Pi (var 2) (var 3)) (bind (var 3) (result (var 2))))"));
    }

    #[test]
    fn comments_separate_tokens_and_preserve_the_checked_input() {
        let plain = read(b"D = #{ Zero; }; D.Zero").unwrap();
        let annotated = "\u{feff}::: doc\u{2028}still doc\r\n\
            D::[[ ignore ]:: here ]]::= #{ Zero; }; D.:::[µ]::x]:::Zero::done";
        assert_eq!(read(annotated.as_bytes()).unwrap(), plain);

        let split = tokens("+::[]::+ Z::[]::ero").unwrap();
        let spellings: Vec<_> = split.iter().map(|t| t.text).collect();
        assert_eq!(spellings, ["+", "+", "Z", "ero"]);
    }

    #[test]
    fn errors_after_or_inside_comments_use_the_original_byte_range() {
        let bad_name = "\u{feff}D = #{ Z; }; ::[[µ\n🦀]]:: D.No";
        let error = read(bad_name.as_bytes()).unwrap_err();
        assert_eq!(error.range, bad_name.rfind("No").unwrap()..bad_name.len());

        for input in ["\u{feff}\u{feff}{}", "{}\u{feff}"] {
            let error = read(input.as_bytes()).unwrap_err();
            let start = input.rfind('\u{feff}').unwrap();
            assert_eq!(error.range, start..start + 3);
        }
        let comma = read(b"D = #{ Z, S; }; D.Z").unwrap_err();
        assert_eq!(comma.range, 8..9);

        let tail = "::[é]:::";
        let unit = format!("D = #{{ Z; }}; D.Z{tail}");
        let error = read(unit.as_bytes()).unwrap_err();
        assert_eq!(error.message, "unterminated block comment");
        assert_eq!(&unit[error.range], tail);

        let mut invalid = b"D = #{ Z; }; D.Z::".to_vec();
        invalid.push(0xff);
        let error = read(&invalid).unwrap_err();
        assert_eq!(error.message, "invalid UTF-8");
        assert_eq!(error.range, invalid.len() - 1..invalid.len());
    }

    #[test]
    fn missing_final_expression_uses_the_profile_constructor() {
        let empty = read(b"").unwrap();
        assert_eq!(read(b":: empty\n").unwrap(), empty);
        assert_eq!(read(b"{ }").unwrap(), empty);
        let source = "unit = #{ Only; }; test : unit = unit.Only;";
        let implicit = read(source.as_bytes()).unwrap();
        assert_eq!(implicit, read(format!("{source} {{}}").as_bytes()).unwrap());
        assert!(read(b"x : ${0} = ").is_err());
        assert!(read(b"(").is_err());
        assert!(read(b"::[ unfinished").is_err());
        let lambda = read(br"f = \ (unit : $ { 0 }) -> $ { 0 } = {};").unwrap();
        assert_eq!(lambda.matches("(profileUnit 1)").count(), 2);
    }

    #[test]
    fn braces_after_an_operator_or_a_projected_key() {
        for op in ["&", "#", "@", "$"] {
            let head = format!(r"{op} = \ (A : $ {{ 0 }}) -> $ {{ 0 }} = A; {op}");
            let grouped = read(format!("{head} ({{}})").as_bytes()).unwrap();
            assert!(grouped.contains("(App (var 0) (profileUnit 1))"));

            let field = format!("D = #{{ {op}; }}; D.{op}");
            let projected = read(format!("{field} ({{}})").as_bytes()).unwrap();
            for gap in ["", " ", "::[gap]::"] {
                let bare = format!("{head}{gap}{{}}");
                assert!(read(bare.as_bytes()).is_err(), "{bare}");
                let argument = format!("{head} {op}{gap}{{}}");
                assert!(read(argument.as_bytes()).is_err(), "{argument}");
                let applied = format!("{field}{gap}{{}}");
                let result = read(applied.as_bytes());
                if op == "@" {
                    assert_eq!(result.unwrap_err().range, field.len() - 1..field.len());
                } else {
                    assert_eq!(result.unwrap(), projected);
                }
            }
        }
    }

    #[test]
    fn maximal_symbol_runs_keep_their_grammatical_roles() {
        let ts = tokens("D=#{ C; }; A->$ { 0 }").unwrap();
        let runs: Vec<_> = ts
            .iter()
            .filter(|t| matches!(t.text, "=#" | "->$"))
            .collect();
        assert_eq!(runs.len(), 2);
        assert_eq!(runs[0].start, 1);
        assert_eq!(runs[1].start, 12);
        for bad in [
            "D=#{ C; }; D.C",
            r"D = \ (A : $ { 0 })->$ { 0 } = #{ C; }; D.C",
        ] {
            assert!(read(bad.as_bytes()).is_err());
        }
        let compact = br"U= #{ Z; }; D=\ (t:U)-> $ { 0 }= #{ K(t:U); }; D.K";
        let spaced = br"U = #{ Z; }; D = \ (t : U) -> $ { 0 } = #{ K(t : U); }; D.K";
        assert_eq!(read(compact).unwrap(), read(spaced).unwrap());
        let named = read(b"D = #{ =#; ->$; }; D.=#").unwrap();
        assert!(named.contains("(keyed \"=#\" (result (var 0)))"));
        assert!(named.ends_with("(var 1)"));
    }
}

#[cfg(all(test, c_reader_test))]
#[test]
fn c_host_reads_the_same_term_and_keeps_the_diagnostic_location() {
    extern "C" {
        fn check_identity_reader(
            input: *const u8,
            len: usize,
            term: *const u8,
            term_len: usize,
        ) -> i32;
    }
    let input = include_bytes!("closed-identity.sigmal");
    let term = read(input).unwrap();
    assert_eq!(
        unsafe { check_identity_reader(input.as_ptr(), input.len(), term.as_ptr(), term.len()) },
        0
    );
}

#[cfg(test)]
#[test]
fn locations_in_decoded_input() {
    let decoded = [
        '\u{feff}', 'U', ' ', '=', ' ', '#', '{', ' ', 'Z', ';', ' ', '}', ';', '\r', '\n',
        '\u{2003}', 'U', '.', 'B', 'a', 'd',
    ];
    let text: String = decoded.into_iter().collect();
    let error = read(text.as_bytes()).unwrap_err();
    assert_eq!(error.range, 22..25);
    assert_eq!(&text[error.range], "Bad");
}

#[cfg(not(any(identity_reader_library, identity_reader_no_std)))]
fn main() -> Result<(), String> {
    use std::io::{self, Read};
    let mut input = Vec::new();
    io::stdin()
        .read_to_end(&mut input)
        .map_err(|e| e.to_string())?;
    let reading = read(&input)
        .map_err(|e| format!("bytes {}..{}: {}", e.range.start, e.range.end, e.message))?;
    println!("{reading}");
    Ok(())
}
