//! Read three identity units for Agda and for Sigmal’s finite function checker.
// shortcut: one prelude carrier and one identity field, extend for a second field or contract.
#![cfg_attr(identity_reader_no_std, no_std)]
extern crate alloc;
#[path = "comment-scanner.rs"]
mod comments;
#[path = "reader-tokens.rs"]
mod reader_tokens;

use alloc::{boxed::Box, collections::BTreeMap, format, string::String, vec, vec::Vec};
use reader_tokens::{tokens, Diagnostic, Parser, Token};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LookupFailure {
    Missing,
    ProviderFailed,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Cause {
    Rejected,
    Lookup { key: String, failure: LookupFailure },
}

type Checked<T> = Result<T, SourceError>;

#[derive(Debug)]
pub struct SourceError {
    pub cause: Cause,
    /// The unit owning the byte range, or None for the client.
    pub unit: Option<String>,
    pub range: core::ops::Range<usize>,
    pub message: String,
}

impl From<Diagnostic> for SourceError {
    fn from(d: Diagnostic) -> Self {
        Self { cause: Cause::Rejected, unit: None, range: d.range, message: d.message }
    }
}

#[derive(Clone, Copy)]
pub enum Input<'a> {
    Source(&'a [u8]),
    Parameter,
    Standard,
}

#[derive(Clone, PartialEq)]
enum Expr {
    Name(String),
    Field(String),
    Number(u8),
    Universe(Box<Expr>),
    Call(Box<Expr>, Box<Expr>),
}

use Expr::*;

impl core::fmt::Display for Expr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Name(v) => f.write_str(v),
            Field(v) => write!(f, "(API.id {v})"),
            Number(n) => write!(f, "{n}"),
            Universe(level) => write!(f, "(Set (asLevel {level}))"),
            Call(head, arg) => write!(f, "({head} {arg})"),
        }
    }
}

enum Decl {
    Lambda(String, Vec<(String, Expr)>, Expr, Expr),
    Record(String, Expr),
    Let(String, Option<Expr>, Expr),
}

pub struct Resolved {
    decls: Vec<Decl>,
    returned: Expr,
    #[cfg(not(identity_reader_no_std))]
    scope: Scope,
}

impl Resolved {
    pub fn native(&self) -> String {
        let mut code = String::new();
        for decl in &self.decls {
            match decl {
                Decl::Lambda(v, binders, result, body) => {
                    let (mut domains, mut args) = (String::new(), String::new());
                    for (x, domain) in binders {
                        domains += &format!(" ({x} : {domain})");
                        args += &format!(" {x}");
                    }
                    code += &format!("  {v} :{domains} → {result}\n  {v}{args} = {body}\n");
                }
                Decl::Record(v, field) => {
                    code += &format!("  {v} : API\n  {v} = record {{ id = {field} }}\n");
                }
                Decl::Let(v, ty, body) => {
                    if let Some(ty) = ty {
                        code += &format!("  {v} : {ty}\n");
                    }
                    code += &format!("  {v} = {body}\n");
                }
            }
        }
        code + &format!("  returned : Nat\n  returned = {}\n", self.returned)
    }
}

// Resolve variables once. The finite model then counts from the nearest binder.
#[derive(Clone, Copy)]
enum Phase<'a> {
    Producer(&'a str),
    Client(Option<u8>),
}

use Phase::*;

type Locals = [(Expr, Option<u8>)];

impl Expr {
    fn numeral(&self, vars: &Locals) -> Option<u8> {
        match self {
            Number(n) => Some(*n),
            Name(_) => vars.iter().rev().find(|(v, _)| v == self)?.1,
            _ => None,
        }
    }

    // A proposal only selects the term to try. Check it at this use, under the actual binders.
    fn at_level(
        &self,
        vars: &Locals,
        proposal: Option<u8>,
        build: impl FnOnce(u8) -> Result<String, String>,
    ) -> Result<String, String> {
        if let Some(k) = self.numeral(vars) {
            return build(k);
        }
        let k = proposal.ok_or_else(|| format!("cannot specialize at {self} in the finite fixture"))?;
        let e = self.term(vars, Client(proposal))?;
        Ok(format!("(guard {} {e} {k} {})", vars.len(), build(k)?))
    }

    fn term(&self, vars: &Locals, phase: Phase<'_>) -> Result<String, String> {
        let index = |expr: &Expr| vars.iter().rev().position(|(v, _)| v == expr);
        if let Some(i) = index(self) {
            return Ok(format!("(var {i})"));
        }
        match (self, phase) {
            (Universe(n), Producer(u)) => match n.as_ref() {
                Name(x) if x == u => Ok("(U u)".into()),
                Number(k) => Ok(format!("(U {k})")),
                _ => Err("unsupported level expression".into()),
            },
            (Universe(n), Client(p)) => n.at_level(vars, p, |k| Ok(format!("(U {k})"))),
            (Call(f, x), Client(p)) if matches!(f.as_ref(), Field(_)) => {
                x.at_level(vars, p, |k| {
                    let slot = Call(f.clone(), Box::new(Number(k)));
                    if let Some(i) = index(&slot) {
                        Ok(format!("(var {i})"))
                    } else if vars.iter().any(|(v, _)| matches!(v, Call(g, _) if g == f)) {
                        Ok(format!("(Let (unaryType {k}) (producer {k}) (var 0))"))
                    } else {
                        Err(format!("cannot specialize {self} in the finite fixture"))
                    }
                })
            }
            // N, zero and successor precede all the client’s other binders.
            (Name(x), Client(_)) if x == "Nat" => Ok(format!("(var {})", vars.len() + 2)),
            (Number(n), Client(_)) => {
                let s = vars.len();
                let z = s + 1;
                Ok(format!("(H.build (var {z}) (var {s}) {n})"))
            }
            (Call(f, x), _) => Ok(format!("(App {} {})", f.term(vars, phase)?, x.term(vars, phase)?)),
            _ => Err(format!("cannot specialize {self} in the finite fixture")),
        }
    }
}

impl Resolved {
    pub fn finite(&self, proposal: Option<u8>) -> Result<String, String> {
        let [Decl::Lambda(id, binders, result, body), Decl::Record(api, Name(field)), lets @ ..] =
            self.decls.as_slice()
        else {
            return Err("expected a producer and wrapper".into());
        };
        let [(level, Name(nat)), rest @ ..] = binders.as_slice() else {
            return Err("missing level binder".into());
        };
        if field != id || nat != "Nat" {
            return Err("expected the wrapper to export the level-generic producer".into());
        }
        let mut vars = Vec::new();
        let mut header = String::new();
        for (x, ty) in rest {
            header += &format!("(bind {} ", ty.term(&vars, Producer(level))?);
            vars.push((Name(x.clone()), None));
        }
        header += &format!("(result {}){}", result.term(&vars, Producer(level))?, ")".repeat(rest.len()));
        let body = body.term(&vars, Producer(level))?;
        let mut code = format!("producer : Nat → Term\nproducer u = abstraction {header} {body}\n");

        let at = |n| Call(Box::new(Field(api.clone())), Box::new(Number(n)));
        let mut vars = vec![(at(0), None), (at(1), None)];
        code += "client = ";
        for decl in lets {
            let Decl::Let(v, ty, value) = decl else { return Err("expected a local".into()) };
            if let Some(ty) = ty {
                code += &format!("(written {} ", ty.term(&vars, Client(proposal))?);
            } else {
                code += "(inferred ";
            }
            code += &format!("{} ", value.term(&vars, Client(proposal))?);
            vars.push((Name(v.clone()), value.numeral(&vars)));
        }
        Ok(code + "(return′ " + &self.returned.term(&vars, Client(proposal))? + &")".repeat(lets.len() + 1) + "\n")
    }
}

#[derive(Clone)]
enum Value {
    Term(Expr),
    Record(String, String),
    Standard,
}

type Scope = BTreeMap<String, Value>;

struct Reader<F> {
    root: F,
    units: BTreeMap<String, Option<Value>>,
    next: usize,
    decls: Vec<Decl>,
}

impl<'a, F: FnMut(&str) -> Result<Input<'a>, LookupFailure>> Reader<F> {
    // Only generated binders and validated numeric values reach the Agda output.
    fn fresh(&mut self) -> String {
        self.next += 1;
        format!("v{}", self.next)
    }

    fn lookup(&mut self, key: Token<'_>) -> Checked<Value> {
        if let Some(value) = self.units.get(key.text) {
            return value.clone().ok_or_else(|| key.error(format!("cycle at .{}", key.text)).into());
        }
        let source = (self.root)(key.text).map_err(|failure| {
            let message = match failure {
                LookupFailure::Missing => format!("missing unit .{}", key.text),
                LookupFailure::ProviderFailed => format!("could not read unit .{}", key.text),
            };
            let Diagnostic { range, message } = key.error(message);
            SourceError {
                cause: Cause::Lookup { key: key.text.into(), failure },
                unit: None, range, message,
            }
        })?;
        self.units.insert(key.text.into(), None);
        let value = match source {
            Input::Source(s) => self.unit(s, &mut Scope::new()).map_err(|mut e| {
                // The innermost source owns the span, including a failed lookup in that source.
                e.unit.get_or_insert_with(|| key.text.into());
                e.message = format!(".{}: {}", key.text, e.message);
                e
            })?,
            Input::Parameter => parameter(),
            Input::Standard => Value::Standard,
        };
        self.units.insert(key.text.into(), Some(value.clone()));
        Ok(value)
    }

    fn expr(&mut self, p: &mut Parser<'_>, scope: &Scope) -> Checked<Expr> {
        self.expr_at(p, scope, false)
    }

    fn expr_at(&mut self, p: &mut Parser<'_>, scope: &Scope, expected: bool) -> Checked<Expr> {
        let mut expr = None;
        loop {
            let t = p.current();
            // An explicit domain can supply an expected type. Replay must still establish Nat.
            let checked = expected || expr.is_some();
            let atom = if p.eat("(") {
                let arg = self.expr_at(p, scope, checked)?;
                p.expect(")")?;
                arg
            } else if p.eat("$") {
                p.expect("{")?;
                let level = self.expr_at(p, scope, true)?;
                p.expect("}")?;
                Universe(Box::new(level))
            } else if t.text.starts_with(|c: char| c.is_ascii_digit()) {
                if t.is_decimal() && !checked {
                    return Err(t.error("a decimal needs a numeric context in this Nat reader").into());
                }
                Number(p.integer(u8::MAX.into())? as u8)
            } else {
                let value = if expr.is_none() && p.eat(".") {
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
                            return Err(key.error("unknown field").into());
                        }
                        Field(v)
                    }
                    Value::Standard => return Err(t.error("select Nat from the prelude").into()),
                }
            };
            expr = Some(match expr {
                None => atom,
                Some(Number(_)) => return Err(t.error("a numeral cannot take an argument").into()),
                Some(head) => Call(Box::new(head), Box::new(atom)),
            });
        }
        expr.ok_or_else(|| p.current().error("expected an expression").into())
    }

    fn unit(&mut self, text: &[u8], scope: &mut Scope) -> Checked<Value> {
        let ts = tokens(text)?;
        let mut p = Parser { rest: &ts, end: text.len() };
        let value = self.body(&mut p, scope)?;
        if !p.rest.is_empty() {
            return Err(p.current().error("trailing tokens").into());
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
                p.eat(";");
                p.expect("}")?;
                let v = self.fresh();
                self.decls.push(Decl::Record(v.clone(), field));
                return Ok(Value::Record(key.text.into(), v));
            }
            let name = if alias { p.identifier()? } else { key };
            p.eat(";");
            for t in ["}", "=", "."] {
                p.expect(t)?;
            }
            let root = p.identifier()?;
            if !matches!(self.lookup(root)?, Value::Standard) || key.text != "Nat" {
                return Err(key.error("expected the standard Nat field").into());
            }
            for t in [".", "core", ".", "prelude", ";"] {
                p.expect(t)?;
            }
            scope.insert(name.text.into(), Value::Term(Name("Nat".into())));
        }

        // Imports can first appear after a local. Emit dependencies before this unit's bindings.
        let mut locals = Vec::new();
        while p.rest.get(1).is_some_and(|t| matches!(t.text, ":" | "=")) {
            let name = if p.eat("_") { None } else { Some(p.identifier()?) };
            let ty = if name.is_some() && p.eat(":") { Some(self.expr(p, scope)?) } else { None };
            p.expect("=")?;
            let body = self.expr_at(p, scope, ty.is_some())?;
            p.expect(";")?;
            let v = self.fresh();
            if let Some(name) = name {
                if scope.insert(name.text.into(), Value::Term(Name(v.clone()))).is_some() {
                    return Err(name.error("duplicate binding").into());
                }
            }
            locals.push(Decl::Let(v, ty, body));
        }

        if !p.eat("\\") {
            let result = self.expr(p, scope)?;
            self.decls.extend(locals);
            return Ok(Value::Term(result));
        }
        let v = self.fresh();
        let mut binders = Vec::new();
        loop {
            p.expect("(")?;
            let name = p.identifier()?;
            p.expect(":")?;
            let domain = self.expr(p, scope)?;
            p.expect(")")?;
            let x = self.fresh();
            scope.insert(name.text.into(), Value::Term(Name(x.clone())));
            binders.push((x, domain));
            if p.peek() != "(" {
                break;
            }
        }
        p.expect("->")?;
        let result = self.expr(p, scope)?;
        p.expect("=")?;
        let body = self.expr_at(p, scope, true)?;
        self.decls.extend(locals);
        self.decls.push(Decl::Lambda(v.clone(), binders, result, body));
        Ok(Value::Term(Name(v)))
    }
}

fn parameter() -> Value {
    Value::Record("id".into(), "given".into())
}

/// Each call starts with a decoded client and an empty cache. Resolve against one
/// pinned table. Only return source bytes after the provider confirms the end.
pub fn read<'a>(
    root: impl FnMut(&str) -> Result<Input<'a>, LookupFailure>,
    client: &str,
    local_api: bool,
) -> Result<Resolved, SourceError> {
    let mut reader = Reader {
        root, units: BTreeMap::new(), next: 0, decls: Vec::new(),
    };
    let mut scope = Scope::new();
    if local_api {
        scope.insert("api".into(), parameter());
    }
    let value = reader.unit(client.as_bytes(), &mut scope)?;
    let Value::Term(v) = value else {
        return Err(SourceError {
            cause: Cause::Rejected, unit: None, range: 0..client.len(), message: "expected a result at Nat".into(),
        });
    };
    Ok(Resolved {
        decls: reader.decls,
        returned: v,
        #[cfg(not(identity_reader_no_std))]
        scope,
    })
}

#[cfg(not(identity_reader_no_std))]
fn main() -> Result<(), String> {
    let load = |path: &str| std::fs::read(path).map_err(|e| e.to_string());
    let args: Vec<_> = std::env::args().skip(1).collect();
    let finite = matches!(args.first(), Some(s) if s == "--finite");
    let paths = if finite { &args[1..] } else { &args[..] };
    let (paths, proposal) = match paths {
        [inputs @ .., k] if finite && inputs.len() == 3 => {
            (inputs, Some(k.parse::<u8>().map_err(|_| "expected a proposed level from 0 to 255")?))
        }
        _ => (paths, None),
    };
    let [id, api, client] = paths else {
        return Err("usage: read-levels [--finite] ID API|--abstract|--parameter CLIENT [LEVEL]".into());
    };
    let local = api == "--parameter";
    let inputs = match api.as_str() {
        "--abstract" | "--parameter" => None,
        path => Some((load(id)?, load(path)?)),
    };
    let root = |key: &str| match key {
        "std" => Ok(Input::Standard),
        "id" => inputs.as_ref().map(|(id, _)| Input::Source(id)).ok_or(LookupFailure::Missing),
        "api" if !local => Ok(inputs.as_ref().map_or(Input::Parameter, |(_, s)| Input::Source(s))),
        _ => Err(LookupFailure::Missing),
    };
    let entry = std::fs::read_to_string(client).map_err(|e| e.to_string())?;
    let resolved = read(root, &entry, local).map_err(|e| {
        let source = e.unit.as_deref().unwrap_or("client");
        format!("{source} bytes {:?}: {}", e.range, e.message)
    })?;
    if finite {
        print!("{}", resolved.finite(proposal)?);
        return Ok(());
    }
    print!("{}", resolved.native());
    let scope = resolved.scope;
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
    const WRAPPER: Input<'_> = Input::Source(API.as_bytes());
    const CLIENT: &str = include_str!("level-client.sigmal");

    fn run(id: &str, api: Input<'_>, client: &str, local: bool) -> (Vec<String>, Result<Resolved, SourceError>) {
        let mut log = Vec::new();
        let result = read(
            |k| {
                log.push(k.to_owned());
                match k {
                    "std" => Ok(Input::Standard),
                    "id" => Ok(Input::Source(id.as_bytes())),
                    "api" => Ok(api),
                    _ => Err(LookupFailure::Missing),
                }
            },
            client,
            local,
        );
        (log, result)
    }

    #[test]
    fn the_same_span_can_belong_to_three_sources() {
        for (id, api, client, unit) in [
            (ID, API, "missing", None),
            (ID, "missing", CLIENT, Some("api")),
            ("missing", API, CLIENT, Some("id")),
        ] {
            let error = run(id, Input::Source(api.as_bytes()), client, false).1.err().unwrap();
            assert_eq!(error.unit.as_deref(), unit);
            assert_eq!(error.range, 0..7);
        }
    }

    #[test]
    fn the_same_range_can_report_three_different_causes() {
        use LookupFailure::*;
        let attempt = |api, producer| read(|k| match k {
            "api" => Ok(Input::Source(api)),
            "id" => producer,
            "x" => Ok(Input::Parameter),
            _ => unreachable!(),
        }, ".api.id", false);
        let check = |api, producer| {
            let error = attempt(api, producer).err().unwrap();
            assert_eq!(error.unit.as_deref(), Some("api"));
            assert_eq!(error.range, 9..11);
            error.cause
        };
        for failure in [Missing, ProviderFailed] {
            assert_eq!(check(API.as_bytes(), Err(failure)), Cause::Lookup { key: "id".into(), failure });
        }
        // The record at .x is present but has only the field id.
        assert!(attempt(b"&{ id=.x.id; }", Err(Missing)).is_ok());
        assert_eq!(check(b"&{ id=.x.no; }", Err(Missing)), Cause::Rejected);
    }

    #[test]
    fn malformed_bytes_belong_to_the_completed_import() {
        let check = |producer| read(|k| match k {
            "api" => Ok(WRAPPER),
            "id" => producer,
            _ => unreachable!(),
        }, ".api.id", false).err().unwrap();
        for (bytes, range) in [
            (&b"(\xf0\x9f"[..], 1..3),
            (&b"\xef\xbb\xbf\xff"[..], 3..4),
        ] {
            let error = check(Ok(Input::Source(bytes)));
            assert_eq!(error.cause, Cause::Rejected);
            assert_eq!(error.unit.as_deref(), Some("id"));
            assert_eq!(error.range, range);
        }
    }

    #[test]
    fn numerals_in_a_client() {
        let client = CLIENT
            .replace("0 Count 3", "0x0 Count 0b0_11")
            .replace("1 ($ { 0 })", "0o1 ($ { (0.0e2) })");
        let expected = run(ID, WRAPPER, CLIENT, false).1.unwrap();
        let actual = run(ID, WRAPPER, &client, false).1.unwrap();
        assert_eq!(actual.native(), expected.native());
        assert_eq!(actual.finite(None).unwrap(), expected.finite(None).unwrap());
        for n in ["2.5", "25.6e1"] {
            let bad = CLIENT.replace("$ { 0 }", &format!("$ {{ {n} }}"));
            assert!(run(ID, WRAPPER, &bad, false).1.is_err());
        }
        let too_large = CLIENT.replace("Count 3", "Count 0x100");
        assert!(run(ID, WRAPPER, &too_large, false).1.is_err());
    }

    #[test]
    fn checked_decimals_match_their_whole_number_spelling() {
        let read_client = |client: &str| run(ID, WRAPPER, client, false).1.unwrap();
        for (from, whole, decimal) in [
            ("0 Count 3", "0 Count 3", "(0.0) Count ((30e-1))"),
            ("1 ($ { 0 })", "1 ($ { 0 })", "1E+0 ($ { 0.0 })"),
            ("0 Count 3", "0 Count 255", "0e999999999 Count 25.5e1"),
            ("Selected = number;", "Selected = 3;", "Selected = (3.0);"),
            ("again answer", "again 3", "again (0.03E2)"),
        ] {
            let expected = read_client(&CLIENT.replace(from, whole));
            let changed = CLIENT.replace(from, decimal);
            assert_ne!(CLIENT, changed);
            let actual = read_client(&changed);
            assert_eq!(actual.native(), expected.native());
            assert_eq!(actual.finite(None).unwrap(), expected.finite(None).unwrap());
        }
    }

    #[test]
    fn decimal_context_stops_at_bindings_and_imports() {
        let error = |client: &str| run(ID, WRAPPER, client, false).1.err().unwrap();
        for unit in [
            "x = (3.0); x", "_ = ((3e0)); 3", "((3.0))", "x : 3.0 = 3; x",
            r"\ (n : $ { 0 }) -> 3.0 = n",
        ] {
            assert!(error(unit).message.contains("needs a numeric context"));
        }
        let later = CLIENT.replace("answer : Selected = number;", "answer = 3.0;");
        assert!(error(&later).message.contains("needs a numeric context"));
        let imported = run("3.0", WRAPPER, CLIENT, false).1.err().unwrap();
        assert!(imported.message.contains(".api: .id: a decimal needs a numeric context"));
        for unit in ["$ { (1.0) 0 }", "x : $ { 0 } = 3.0 4; x"] {
            assert_eq!(error(unit).message, "a numeral cannot take an argument");
        }
        for (n, reason) in [
            ("3.1", "expected an exact integer"), ("5e-1", "expected an exact integer"),
            ("2.56e2", "exceeds 255"), ("1e999999999", "exceeds 255"),
        ] {
            let client = CLIENT.replace("Count 3", &format!("Count ({n})"));
            let err = error(&client);
            assert!(err.message.contains(reason));
            assert_eq!(&client[err.range], n);
        }
    }

    #[test]
    fn record_and_selections_without_final_semicolons() {
        let original = run(ID, WRAPPER, CLIENT, false).1.unwrap();
        let id = ID.replace("Nat; }", "Nat }");
        let api = API.replace(".id; }", ".id }");
        let client = CLIENT.replace("Count; }", "Count }");
        assert!(id != ID && api != API && client != CLIENT);
        let (log, result) = run(&id, Input::Source(api.as_bytes()), &client, false);
        let result = result.unwrap();
        assert_eq!(log, ["std", "api", "id"]);
        assert_eq!(result.native(), original.native());
        assert_eq!(result.finite(None).unwrap(), original.finite(None).unwrap());

        let broken = client.replace(".prelude;", ".prelude");
        assert!(run(&id, Input::Source(api.as_bytes()), &broken, false).1.is_err());
    }

    #[test]
    fn imports_follow_the_client_and_the_wrapper() {
        let (log, code) = run(ID, WRAPPER, CLIENT, false);
        let original = code.unwrap();
        assert_eq!(log, ["std", "api", "id"]);
        let (log, opaque) = run(ID, Input::Parameter, CLIENT, false);
        assert_eq!(log, ["std", "api"]);
        let (log, local) = run(ID, WRAPPER, &CLIENT.replace(".api", "api"), true);
        assert_eq!(log, ["std"]);
        let opaque = opaque.unwrap();
        assert_eq!(local.unwrap().native(), opaque.native());
        assert_ne!(opaque.native(), original.native());
        assert!(opaque.finite(None).is_err());
        let alias = CLIENT.replace("Count", "v1").replace(".api.id", ".api.get");
        let renamed = API.replace("id =", "get =");
        let renamed_id = ID.replace("u : Nat", "given : Nat").replace("{ u }", "{ given }");
        let (log, result) = run(&renamed_id, Input::Source(renamed.as_bytes()), &alias, false);
        assert_eq!(log, ["std", "api", "id"]);
        let result = result.unwrap();
        assert_eq!(result.native(), original.native());
        assert_eq!(result.finite(None).unwrap(), original.finite(None).unwrap());
        let (_, missing) = run(ID, Input::Source(renamed.as_bytes()), CLIENT, false);
        assert_eq!(missing.err().unwrap().message, "unknown field");
    }

    #[test]
    fn specialization_needs_a_level_at_each_use() {
        let finite = |id: &str, client: &str| {
            run(id, WRAPPER, client, false).1.unwrap().finite(None)
        };
        assert!(finite(&ID.replace("= x", "= u"), CLIENT).is_err());
        for arg in ["", " number"] {
            assert!(finite(ID, &CLIENT.replace(" 0 Selected", arg)).is_err());
        }
        assert!(finite(ID, &CLIENT.replace(": Selected ", " ")).unwrap().contains("(inferred (var 2) "));
    }

    #[test]
    fn only_computed_levels_need_a_proposal() {
        let resolve = |client: &str| run(ID, WRAPPER, client, false).1.unwrap();
        let direct = resolve(CLIENT);
        assert_eq!(direct.finite(None).unwrap(), direct.finite(Some(2)).unwrap());
        let client = CLIENT.replace("0 Count 3", "0 Count 2")
            .replace("0 Selected", "0 Selected; _ = .api.id number ($ { 1 }) ($ { 0 })");
        let computed = resolve(&client);
        assert!(computed.finite(None).is_err());
        let term = computed.finite(Some(2)).unwrap();
        assert!(term.contains("(guard 5 (var 2) 2 (Let (unaryType 2) (producer 2) (var 0)))"));
        let nested = CLIENT.replace("0 Count 3", "0 Count 0")
            .replace("$ { 0 }", "$ { .api.id number Count 0 }");
        let term = resolve(&nested).finite(Some(0)).unwrap();
        assert_eq!(term.matches("(guard ").count(), 2);
    }

    #[test]
    fn only_level_uses_unfold_local_numerals() {
        let resolve = |client: &str| run(ID, WRAPPER, client, false).1.unwrap();
        let direct = CLIENT.replace("number =", "lo : Count = 0.0; k = lo; hi = 1; number =");
        let named = direct.replace("0 Count 3", "k Count 3")
            .replace("1 ($ { 0 })", "hi ($ { k })").replace("0 Selected", "lo Selected");
        let literal = resolve(&direct);
        let aliases = resolve(&named);
        assert_ne!(literal.native(), aliases.native());
        assert_eq!(literal.finite(None).unwrap(), aliases.finite(None).unwrap());
        let value = resolve(&named.replace("k Count 3", "k Count k")).finite(None).unwrap();
        assert!(value.contains("(App (App (var 4) (var 7)) (var 1))"));
        for n in [2, 3, 255] {
            let level = format!("hi = {n}");
            let code = resolve(&named.replace("hi = 1", &level)).finite(None).unwrap();
            assert!(code.contains(&format!("(Let (unaryType {n}) (producer {n}) (var 0))")));
        }
    }

    #[test]
    fn level_binders_use_resolved_names() {
        let changed = ID.replace("(x : A) -> A = x", "(u : A) -> A = u");
        assert_ne!(ID, changed);
        let finite = |source: &str| run(source, WRAPPER, CLIENT, false).1.unwrap().finite(None);
        assert_eq!(finite(&changed).unwrap(), finite(ID).unwrap());
        assert!(finite(&changed.replace("-> A = u", "-> $ { u } = A")).is_err());
    }

    #[test]
    fn another_record_cannot_use_the_producer_body() {
        let client = CLIENT.replace("0 Selected", "0 Selected; _ = api.id 2 ($ { 1 }) ($ { 0 })");
        let result = run(ID, WRAPPER, &client, true).1.unwrap();
        assert!(result.finite(None).is_err());
    }

    #[test]
    fn discarded_calls_still_request_their_imports() {
        let client = "&{ Nat = Count; } = .std.core.prelude;
            _ = .api.id 0 Count 4;
            _ = .api.id 0 Count 5;
            3";
        let (log, result) = run(ID, WRAPPER, client, false);
        assert_eq!(log, ["std", "api", "id"]);
        let result = result.unwrap();
        assert_eq!(result.scope.len(), 1);
        assert!(result.scope.contains_key("Count"));
        assert_eq!(result.finite(None).unwrap().matches("(inferred ").count(), 2);
        let (_, missing) = run(ID, WRAPPER, &client.replace(".api", ".other"), false);
        assert_eq!(missing.err().unwrap().message, "missing unit .other");
        let (_, cycle) = run(".api.id", WRAPPER, client, false);
        assert!(cycle.err().unwrap().message.contains(".api: .id: cycle at .api"));
    }

    #[test]
    fn dependencies_have_their_own_scope() {
        let failure = |id: &str, api: &str, client: &str| {
            run(id, Input::Source(api.as_bytes()), client, false).1.err().unwrap().message
        };
        assert!(failure(&ID.replace("u : Nat", "u : Count"), API, CLIENT).contains("unbound Count"));
        assert!(failure(&ID.replace("{ u }", "{ given }"), API, CLIENT).contains("unbound given"));
        assert!(failure(ID, &API.replace(".id", ".id more"), CLIENT).contains("unbound more"));
        assert!(failure(ID, API, &CLIENT.replace("0 Count", "0 Nat")).contains("unbound Nat"));
        assert!(failure(ID, &API.replace(".id", ".none"), CLIENT).contains("missing unit .none"));
        assert!(failure(".api.id", API, CLIENT).contains(".api: .id: cycle at .api"));
    }
}
