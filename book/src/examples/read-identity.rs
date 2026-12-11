use std::io::{self, Read};

type Checked<T> = Result<T, String>;

fn name(token: &str) -> bool {
    token
        .as_bytes()
        .first()
        .is_some_and(u8::is_ascii_alphabetic)
}

fn tokens(mut source: &str) -> Checked<Vec<&str>> {
    let mut out = Vec::new();
    while let Some(&first) = source.as_bytes().first() {
        if first.is_ascii_whitespace() {
            source = &source[1..];
            continue;
        }
        let n = if first.is_ascii_alphanumeric() {
            source.bytes().take_while(u8::is_ascii_alphanumeric).count()
        } else if source.starts_with("->") {
            2
        } else if b"\\#$.{}():;=".contains(&first) {
            1
        } else {
            return Err(format!("unsupported source at {:?}", source.chars().next()));
        };
        out.push(&source[..n]);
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

fn variable(scope: &[Slot], root: &str, key: Option<&str>) -> Checked<String> {
    let head = scope
        .iter()
        .rposition(|s| match s {
            Slot::Local(n) | Slot::Family(n) => n == root,
            _ => false,
        })
        .ok_or_else(|| format!("unknown name {root}"))?;
    let slot = if let Some(key) = key {
        scope
            .iter()
            .rposition(|s| {
                matches!(s,
                    Slot::Constructor { owner, key: k } if *owner == head && k == key
                )
            })
            .ok_or_else(|| format!("no constructor {root}.{key} in this scope"))?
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
    rest: &'a [&'a str],
}

impl<'a> Parser<'a> {
    fn peek(&self) -> &str {
        self.rest.first().copied().unwrap_or("")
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
            Err(format!("expected {token:?}, found {:?}", self.peek()))
        }
    }

    fn identifier(&mut self) -> Checked<String> {
        if !name(self.peek()) {
            return Err(format!("expected a name, found {:?}", self.peek()));
        }
        let (key, rest) = self.rest.split_first().unwrap();
        self.rest = rest;
        Ok((*key).into())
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
                variable(scope, &root, key.as_deref())?
            } else {
                break;
            };
            term = Some(match term {
                None => arg,
                Some(f) => format!("(App {f} {arg})"),
            });
        }
        term.ok_or_else(|| format!("expected a term, found {:?}", self.peek()))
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
            scope.push(Slot::Local(param));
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
            if keys.contains(&k) {
                return Err(format!("duplicate constructor {key}.{k}"));
            }
            let signature = if self.eat(":") {
                self.constructor(&inner)?
            } else if parameters == 0 {
                "(result (var 0))".into()
            } else {
                return Err("this fixture needs an explicit indexed constructor result".into());
            };
            self.expect(";")?;
            ctors.push(format!("(keyed \"{k}\" {signature})"));
            keys.push(k);
        }
        scope.push(Slot::Family(key.into()));
        scope.extend(keys.into_iter().map(|key| Slot::Constructor { owner, key }));
        Ok(format!("(decl {h} {})", list(&ctors)))
    }

    fn unit(&mut self) -> Checked<String> {
        let mut scope = Vec::new();
        let mut families = Vec::new();
        let mut lets = Vec::new();
        while name(self.peek()) && matches!(self.rest.get(1), Some(&":" | &"=")) {
            let key = self.identifier()?;
            if scope
                .iter()
                .any(|slot| matches!(slot, Slot::Local(n) | Slot::Family(n) if n == &key))
            {
                return Err(format!("duplicate unit binding {key}"));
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
                        return Err("this fixture needs families before local definitions".into());
                    }
                    families.push(self.family(&key, &mut scope, inner, &h)?);
                    None
                } else if lambda {
                    let value = self.expr(&inner)?;
                    Some((
                        format!("(signature {h})"),
                        format!("(abstraction {h} {value})"),
                    ))
                } else {
                    return Err("this fixture needs a lambda or an annotated value".into());
                }
            };
            if let Some(definition) = local {
                lets.push(definition);
                scope.push(Slot::Local(key));
            }
            self.expect(";")?;
        }
        let mut body = self.expr(&scope)?;
        if !self.rest.is_empty() {
            return Err(format!("unexpected trailing token {:?}", self.peek()));
        }
        for (ty, value) in lets.into_iter().rev() {
            body = format!("(Let {ty} {value} {body})");
        }
        Ok(format!("reading {} {body}", list(&families)))
    }
}

fn main() -> Result<(), String> {
    let mut source = String::new();
    io::stdin()
        .read_to_string(&mut source)
        .map_err(|e| e.to_string())?;
    let input = tokens(&source)?;
    let reading = Parser { rest: &input }.unit()?;
    println!("{reading}");
    Ok(())
}
