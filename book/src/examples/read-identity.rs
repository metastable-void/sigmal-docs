#![cfg_attr(identity_reader_no_std, no_std)]

extern crate alloc;

#[path = "comment-scanner.rs"]
mod comments;
use comments::{FenceError, Source};

use alloc::boxed::Box;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::ffi::c_void;
use core::ops::Range;

#[derive(Debug)]
pub struct Diagnostic {
    pub range: Range<usize>,
    pub message: String,
}

type Checked<T> = Result<T, Diagnostic>;

#[derive(Clone, Copy)]
struct Token<'a> {
    text: &'a str,
    start: usize,
}

impl Token<'_> {
    fn error(self, message: impl Into<String>) -> Diagnostic {
        Diagnostic {
            range: self.start..self.start + self.text.len(),
            message: message.into(),
        }
    }
}

fn symbol_byte(b: u8) -> bool {
    b"!#$%&'*+-/<=>?@[]^|~".contains(&b)
}

fn name(token: &str) -> bool {
    let Some(&first) = token.as_bytes().first() else {
        return false;
    };
    first.is_ascii_alphabetic()
        || (first == b'_' && token != "_")
        || (symbol_byte(first) && !matches!(token, "=" | "->" | "=>"))
}

fn tokens(input: &str) -> Checked<Vec<Token<'_>>> {
    let mut out = Vec::new();
    let mut source = input.strip_prefix('\u{feff}').unwrap_or(input);
    while let Some(c) = source.chars().next() {
        let start = input.len() - source.len();
        if c.is_whitespace() {
            source = &source[c.len_utf8()..];
            continue;
        }
        if source.starts_with("::") {
            let mut comment = Source {
                chars: source.chars().map(Ok::<_, FenceError>).peekable(),
                offset: start,
            };
            comment.at_colon().map_err(|error| Diagnostic {
                range: start..comment.offset,
                message: match error {
                    FenceError::Unterminated => "unterminated block comment",
                    FenceError::PositionTooLarge => "source position exceeds reader range",
                }
                .into(),
            })?;
            source = &input[comment.offset..];
            continue;
        }
        let n = if c.is_ascii_alphanumeric() || c == '_' {
            source
                .bytes()
                .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
                .count()
        } else if c.is_ascii() && symbol_byte(c as u8) {
            source.bytes().take_while(|b| symbol_byte(*b)).count()
        } else if c.is_ascii() && b"\\.{}():;".contains(&(c as u8)) {
            1
        } else {
            return Err(Token {
                text: &source[..c.len_utf8()],
                start,
            }
            .error(format!("unsupported source character {c:?}")));
        };
        out.push(Token {
            text: &source[..n],
            start,
        });
        source = &source[n..];
    }
    Ok(out)
}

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

struct Parser<'a> {
    rest: &'a [Token<'a>],
    end: usize,
}

impl<'a> Parser<'a> {
    fn current(&self) -> Token<'a> {
        self.rest.first().copied().unwrap_or(Token {
            text: "",
            start: self.end,
        })
    }

    fn peek(&self) -> &'a str {
        self.current().text
    }

    fn eat(&mut self, token: &str) -> bool {
        if self.peek() != token {
            return false;
        }
        self.rest = &self.rest[1..];
        true
    }

    fn brace_form(&self, prefix: &str) -> bool {
        self.peek() == prefix && self.rest.get(1).is_some_and(|t| t.text == "{")
    }

    fn expect(&mut self, token: &str) -> Checked<()> {
        if self.eat(token) {
            Ok(())
        } else {
            Err(self
                .current()
                .error(format!("expected {token:?}, found {:?}", self.peek())))
        }
    }

    fn identifier(&mut self) -> Checked<Token<'a>> {
        let token = self.current();
        if !name(token.text) {
            return Err(token.error(format!("expected a name, found {:?}", token.text)));
        }
        self.rest = &self.rest[1..];
        Ok(token)
    }

    fn application(&mut self, scope: &[Slot]) -> Checked<Expr> {
        let mut term: Option<Expr> = None;
        loop {
            let arg = if self.eat("(") {
                let t = self.expr(scope)?;
                self.expect(")")?;
                t
            } else if self.brace_form("$") {
                self.expect("$")?;
                self.expect("{")?;
                self.expect("0")?;
                self.expect("}")?;
                Expr::Term("(U 0)".into())
            } else if name(self.peek()) && !matches!(self.peek(), "^" | "&@" | "#@") {
                let root = self.identifier()?;
                let key = if self.eat(".") {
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
        let mut body = self.expr(&scope)?.term();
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
