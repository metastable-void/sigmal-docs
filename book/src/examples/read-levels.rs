//! Replay the three universe-generic identity units with Agda's noncumulative universes.
// shortcut: one prelude carrier and one identity field, extend for a second field or contract.
extern crate alloc;
#[path = "comment-scanner.rs"]
mod comments;
#[path = "reader-tokens.rs"]
mod reader_tokens;

use reader_tokens::{tokens, Checked, Diagnostic, Parser, Token};
use std::collections::BTreeMap;

#[derive(Clone, Copy)]
enum Input<'a> {
    Source(&'a str),
    Parameter,
    Standard,
}

#[derive(Clone)]
enum Value {
    Term(String),
    Record(String, String),
    Standard,
}

type Scope = BTreeMap<String, Value>;

struct Reader<F> {
    root: F,
    units: BTreeMap<String, Option<Value>>,
    next: usize,
    code: String,
}

impl<'a, F: FnMut(&str) -> Option<Input<'a>>> Reader<F> {
    // Only generated binders and validated numeric values reach the Agda output.
    fn fresh(&mut self) -> String {
        self.next += 1;
        format!("v{}", self.next)
    }

    fn lookup(&mut self, key: Token<'_>) -> Checked<Value> {
        if let Some(value) = self.units.get(key.text) {
            return value.clone().ok_or_else(|| key.error(format!("cycle at .{}", key.text)));
        }
        let Some(source) = (self.root)(key.text) else {
            return Err(key.error(format!("missing unit .{}", key.text)));
        };
        self.units.insert(key.text.into(), None);
        let value = match source {
            Input::Source(s) => self.unit(s, &mut Scope::new()).map_err(|mut e| {
                e.message = format!(".{}: {}", key.text, e.message);
                e
            })?,
            Input::Parameter => parameter(),
            Input::Standard => Value::Standard,
        };
        self.units.insert(key.text.into(), Some(value.clone()));
        Ok(value)
    }

    fn expr(&mut self, p: &mut Parser<'_>, scope: &Scope) -> Checked<String> {
        let mut terms = Vec::new();
        loop {
            let t = p.current();
            let atom = if p.eat("(") {
                let arg = self.expr(p, scope)?;
                p.expect(")")?;
                arg
            } else if p.eat("$") {
                p.expect("{")?;
                let level = self.expr(p, scope)?;
                p.expect("}")?;
                format!("(Set (asLevel {level}))")
            } else if t.text.starts_with(|c: char| c.is_ascii_digit()) {
                p.eat(t.text);
                t.text.parse::<u8>().map_err(|_| t.error("expected a small decimal"))?.to_string()
            } else {
                let value = if terms.is_empty() && p.eat(".") {
                    self.lookup(p.identifier()?)?
                } else if t.text.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') {
                    p.identifier()?;
                    scope.get(t.text).cloned().ok_or_else(|| t.error(format!("unbound {}", t.text)))?
                } else {
                    break;
                };
                match value {
                    Value::Term(v) => v,
                    Value::Record(name, v) => {
                        p.expect(".")?;
                        let key = p.identifier()?;
                        if key.text != name {
                            return Err(key.error("unknown field"));
                        }
                        format!("(API.id {v})")
                    }
                    Value::Standard => return Err(t.error("select Nat from the prelude")),
                }
            };
            terms.push(atom);
        }
        match terms.len() {
            0 => Err(p.current().error("expected an expression")),
            1 => Ok(terms.pop().unwrap()),
            _ => Ok(format!("({})", terms.join(" "))),
        }
    }

    fn unit(&mut self, text: &str, scope: &mut Scope) -> Checked<Value> {
        let ts = tokens(text)?;
        let mut p = Parser { rest: &ts, end: text.len() };
        let value = self.body(&mut p, scope)?;
        if !p.rest.is_empty() {
            return Err(p.current().error("trailing tokens"));
        }
        Ok(value)
    }

    fn body(&mut self, p: &mut Parser<'_>, scope: &mut Scope) -> Checked<Value> {
        if p.eat("&") {
            p.expect("{")?;
            let key = p.identifier()?;
            let alias = p.eat("=");
            if alias && p.peek() == "." {
                let field = self.expr(p, scope)?;
                p.expect(";")?;
                p.expect("}")?;
                let v = self.fresh();
                self.code += &format!("  {v} : API\n  {v} = record {{ id = {field} }}\n");
                return Ok(Value::Record(key.text.into(), v));
            }
            let name = if alias { p.identifier()? } else { key };
            for t in [";", "}", "=", "."] {
                p.expect(t)?;
            }
            let root = p.identifier()?;
            if !matches!(self.lookup(root)?, Value::Standard) || key.text != "Nat" {
                return Err(key.error("expected the standard Nat field"));
            }
            for t in [".", "core", ".", "prelude", ";"] {
                p.expect(t)?;
            }
            scope.insert(name.text.into(), Value::Term("Nat".into()));
        }

        while p.rest.get(1).is_some_and(|t| matches!(t.text, ":" | "=")) {
            let name = p.identifier()?;
            let ty = if p.eat(":") { Some(self.expr(p, scope)?) } else { None };
            p.expect("=")?;
            let body = self.expr(p, scope)?;
            p.expect(";")?;
            let v = self.fresh();
            if scope.insert(name.text.into(), Value::Term(v.clone())).is_some() {
                return Err(name.error("duplicate binding"));
            }
            if let Some(ty) = ty {
                self.code += &format!("  {v} : {ty}\n");
            }
            self.code += &format!("  {v} = {body}\n");
        }

        if !p.eat("\\") {
            return self.expr(p, scope).map(Value::Term);
        }
        let v = self.fresh();
        let (mut domains, mut args) = (String::new(), String::new());
        loop {
            p.expect("(")?;
            let name = p.identifier()?;
            p.expect(":")?;
            let domain = self.expr(p, scope)?;
            p.expect(")")?;
            let x = self.fresh();
            scope.insert(name.text.into(), Value::Term(x.clone()));
            domains += &format!(" ({x} : {domain})");
            args += &format!(" {x}");
            if p.peek() != "(" {
                break;
            }
        }
        p.expect("->")?;
        let result = self.expr(p, scope)?;
        p.expect("=")?;
        let body = self.expr(p, scope)?;
        self.code += &format!("  {v} :{domains} → {result}\n  {v}{args} = {body}\n");
        Ok(Value::Term(v))
    }
}

fn parameter() -> Value {
    Value::Record("id".into(), "given".into())
}

fn read<'a>(
    root: impl FnMut(&str) -> Option<Input<'a>>,
    client: &str,
    local_api: bool,
) -> Checked<(String, Scope)> {
    let mut reader = Reader { root, units: BTreeMap::new(), next: 0, code: String::new() };
    let mut scope = Scope::new();
    if local_api {
        scope.insert("api".into(), parameter());
    }
    let Value::Term(v) = reader.unit(client, &mut scope)? else {
        return Err(Diagnostic { range: 0..client.len(), message: "expected a result at Nat".into() });
    };
    reader.code += &format!("  returned : Nat\n  returned = {v}\n");
    Ok((reader.code, scope))
}

fn main() -> Result<(), String> {
    let load = |path: &str| std::fs::read_to_string(path).map_err(|e| e.to_string());
    let args: Vec<_> = std::env::args().skip(1).collect();
    let [id, api, client] = args.as_slice() else {
        return Err("usage: read-levels ID API|--abstract|--parameter CLIENT".into());
    };
    let local = api == "--parameter";
    let inputs = match api.as_str() {
        "--abstract" | "--parameter" => None,
        path => Some((load(id)?, load(path)?)),
    };
    let root = |key: &str| match key {
        "std" => Some(Input::Standard),
        "id" => inputs.as_ref().map(|(id, _)| Input::Source(id)),
        "api" if !local => Some(inputs.as_ref().map_or(Input::Parameter, |(_, s)| Input::Source(s))),
        _ => None,
    };
    let (code, scope) =
        read(root, &load(client)?, local).map_err(|e| format!("bytes {:?}: {}", e.range, e.message))?;
    print!("{code}");
    let reference = if inputs.is_some() { "provider" } else { "given" };
    println!("  module Expected = Client {reference}");
    for (name, field) in [("number", "number"), ("Selected", "selected"), ("again", "again")] {
        let Some(Value::Term(actual)) = scope.get(name) else { return Err(format!("missing {name}")) };
        println!("  checked-{field} : {actual} ≡ Expected.{field}\n  checked-{field} = refl");
    }
    if let Some(Value::Term(actual)) = scope.get("answer") {
        println!("  -- answer = {actual}");
        if inputs.is_some() {
            println!("  checked-answer : {actual} ≡ ImportedIdentity.answer\n  checked-answer = refl");
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    const ID: &str = include_str!("level-identity.sigmal");
    const API: &str = include_str!("level-api.sigmal");
    const CLIENT: &str = include_str!("level-client.sigmal");

    fn run(id: &str, api: Input<'_>, client: &str, local: bool) -> (Vec<String>, Checked<String>) {
        let mut log = Vec::new();
        let result = read(
            |k| {
                log.push(k.to_owned());
                match k {
                    "std" => Some(Input::Standard),
                    "id" => Some(Input::Source(id)),
                    "api" => Some(api),
                    _ => None,
                }
            },
            client,
            local,
        )
        .map(|(code, _)| code);
        (log, result)
    }

    #[test]
    fn imports_follow_the_client_and_the_wrapper() {
        let (log, code) = run(ID, Input::Source(API), CLIENT, false);
        let original = code.unwrap();
        assert_eq!(log, ["std", "api", "id"]);
        let (log, opaque) = run(ID, Input::Parameter, CLIENT, false);
        assert_eq!(log, ["std", "api"]);
        let (log, local) = run(ID, Input::Source(API), &CLIENT.replace(".api", "api"), true);
        assert_eq!(log, ["std"]);
        assert_eq!(local.unwrap(), opaque.as_ref().unwrap().as_str());
        assert_ne!(opaque.unwrap(), original);
        let alias = CLIENT.replace("Count", "v1").replace(".api.id", ".api.get");
        let renamed = API.replace("id =", "get =");
        let renamed_id = ID.replace("u : Nat", "given : Nat").replace("{ u }", "{ given }");
        let (log, result) = run(&renamed_id, Input::Source(&renamed), &alias, false);
        assert_eq!(log, ["std", "api", "id"]);
        assert_eq!(result.unwrap(), original);
        let (_, missing) = run(ID, Input::Source(&renamed), CLIENT, false);
        assert_eq!(missing.unwrap_err().message, "unknown field");
    }

    #[test]
    fn dependencies_have_their_own_scope() {
        let failure = |id: &str, api: &str, client: &str| {
            run(id, Input::Source(api), client, false).1.unwrap_err().message
        };
        assert!(failure(&ID.replace("u : Nat", "u : Count"), API, CLIENT).contains("unbound Count"));
        assert!(failure(&ID.replace("{ u }", "{ given }"), API, CLIENT).contains("unbound given"));
        assert!(failure(ID, &API.replace(".id", ".id more"), CLIENT).contains("unbound more"));
        assert!(failure(ID, API, &CLIENT.replace("0 Count", "0 Nat")).contains("unbound Nat"));
        assert!(failure(ID, &API.replace(".id", ".none"), CLIENT).contains("missing unit .none"));
        assert!(failure(".api.id", API, CLIENT).contains(".api: .id: cycle at .api"));
    }
}
