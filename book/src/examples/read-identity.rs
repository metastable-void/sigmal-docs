use std::ops::Range;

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

fn name(token: &str) -> bool {
    token
        .as_bytes()
        .first()
        .is_some_and(u8::is_ascii_alphabetic)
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
        let n = if c.is_ascii_alphanumeric() {
            source.bytes().take_while(u8::is_ascii_alphanumeric).count()
        } else if source.starts_with("->") {
            2
        } else if c.is_ascii() && b"\\#$.{}():;=".contains(&(c as u8)) {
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

// Only constructor keys enter Agda strings, and the lexer restricts them to ASCII names.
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

    fn application(&mut self, scope: &[Slot]) -> Checked<String> {
        let mut term = None;
        loop {
            let arg = if self.eat("(") {
                let t = self.expr(scope)?;
                self.expect(")")?;
                t
            } else if self.eat("$") {
                self.expect("{")?;
                self.expect("0")?;
                self.expect("}")?;
                "(U 0)".into()
            } else if name(self.peek()) {
                let root = self.identifier()?;
                let key = if self.eat(".") {
                    Some(self.identifier()?)
                } else {
                    None
                };
                variable(scope, root, key)?
            } else {
                break;
            };
            term = Some(match term {
                None => arg,
                Some(f) => format!("(App {f} {arg})"),
            });
        }
        term.ok_or_else(|| {
            self.current()
                .error(format!("expected a term, found {:?}", self.peek()))
        })
    }

    fn expr(&mut self, scope: &[Slot]) -> Checked<String> {
        let domain = self.application(scope)?;
        if !self.eat("->") {
            return Ok(domain);
        }
        let mut inner = scope.to_vec();
        inner.push(Slot::Anonymous);
        Ok(format!("(Pi {domain} {})", self.expr(&inner)?))
    }

    fn lambda_header(&mut self, scope: &mut Vec<Slot>) -> Checked<String> {
        let mut domains = Vec::new();
        self.expect("(")?;
        loop {
            let param = self.identifier()?;
            self.expect(":")?;
            domains.push(self.expr(scope)?);
            self.expect(")")?;
            scope.push(Slot::Local(param.text.into()));
            if !self.eat("(") {
                break;
            }
        }
        self.expect("->")?;
        let result = self.expr(scope)?;
        self.expect("=")?;
        Ok(header(&domains, result))
    }

    fn constructor(&mut self, scope: &[Slot]) -> Checked<String> {
        let mut scope = scope.to_vec();
        let mut fields = Vec::new();
        loop {
            let t = self.application(&scope)?;
            if !self.eat("->") {
                return Ok(header(&fields, t));
            }
            fields.push(t);
            scope.push(Slot::Anonymous);
        }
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
        let parameters = inner.len() - owner - 1;
        let mut ctors = Vec::new();
        let mut keys = Vec::new();
        self.expect("{")?;
        while !self.eat("}") {
            let k = self.identifier()?;
            if keys.contains(&k.text) {
                return Err(k.error(format!("duplicate constructor {key}.{}", k.text)));
            }
            let signature = if self.eat(":") {
                self.constructor(&inner)?
            } else if parameters == 0 {
                "(result (var 0))".into()
            } else {
                return Err(k.error("this fixture needs an explicit indexed constructor result"));
            };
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
                let ty = self.expr(&scope)?;
                self.expect("=")?;
                Some((ty, self.expr(&scope)?))
            } else {
                self.expect("=")?;
                let mut inner = scope.clone();
                let lambda = self.eat("\\");
                let h = if lambda {
                    self.lambda_header(&mut inner)?
                } else {
                    "(result (U 0))".into()
                };
                if self.eat("#") {
                    if !lets.is_empty() {
                        return Err(
                            key.error("this fixture needs families before local definitions")
                        );
                    }
                    families.push(self.family(key.text, &mut scope, inner, &h)?);
                    None
                } else if lambda {
                    let value = self.expr(&inner)?;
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
        let mut body = self.expr(&scope)?;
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
    let source = std::str::from_utf8(input).map_err(|error| {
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
    context: *mut std::ffi::c_void,
    value: unsafe extern "C" fn(*mut std::ffi::c_void, *const u8, usize),
    diagnostic: unsafe extern "C" fn(*mut std::ffi::c_void, usize, usize, *const u8, usize),
) -> i32 {
    let bytes = if len == 0 {
        &[]
    } else {
        // The caller lends one initialized, readable allocation for this call.
        unsafe { std::slice::from_raw_parts(input, len) }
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

#[cfg(not(identity_reader_library))]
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
