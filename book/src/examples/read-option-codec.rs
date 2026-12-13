//! Hosted driver for the two-byte option source fixture. It normalizes the unit,
//! checks the exported round-trip claim and its proof arms, and prints Rust for
//! the exported `encode` and `decode`. Pass `--opaque` to keep `sameByte` stuck.
// shortcut: compare the codec’s first-order values only until the general kernel checks the unit.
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
    Num(u8),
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
    result: Expr,
    body: Expr,
}

type Env = Vec<(String, Value)>;
type Run<T> = Result<T, String>;

// Both fixture inputs stand for the same seven bindings. Only sameByte's transparency changes.
#[derive(Clone, Copy, Debug, PartialEq)]
enum WireInputs { Transparent, Opaque }

#[derive(Clone, Debug)]
enum Value {
    Neutral(String),
    Num(u8),
    Universe,
    Family(&'static str, Vec<Value>),
    Ctor(&'static str, &'static str, Vec<Value>),
    Record(bool, Vec<(String, Value)>),
    Closure(Rc<Lambda>, Env, Vec<Value>),
    SameByte(WireInputs, Vec<Value>),
    Proj(Box<Value>, String),
    Match(Box<Value>, Vec<(&'static str, Vec<String>, Value)>),
    StuckProof, // Its motive and branches are checked separately from first-order conversion.
}

// In these four families the checked set of constructor keys determines the family.
fn agrees(a: &Value, b: &Value) -> bool {
    fn under<'a>(a: &'a Value, b: &'a Value, bound: &mut Vec<(&'a str, &'a str)>) -> bool {
        use Value::*;
        match (a, b) {
            (Neutral(x), Neutral(y)) => {
                let left = bound.iter().rposition(|(l, _)| x == l);
                let right = bound.iter().rposition(|(_, r)| y == r);
                left == right && (left.is_some() || x == y)
            }
            (Num(x), Num(y)) => x == y,
            (Universe, Universe) => true,
            (Family(f, xs), Family(g, ys)) if f == g => args(xs, ys, bound),
            (Ctor(f, c, xs), Ctor(g, d, ys)) if f == g && c == d => args(xs, ys, bound),
            (SameByte(f, xs), SameByte(g, ys)) if f == g && xs.len() == 2 => args(xs, ys, bound),
            (Proj(x, k), Proj(y, j)) => k == j && under(x, y, bound),
            (Record(t, xs), Record(u, ys)) => t == u && xs.len() == ys.len() &&
                xs.iter().zip(ys).all(|((k, x), (j, y))| k == j && under(x, y, bound)),
            (Match(x, xs), Match(y, ys)) => under(x, y, bound) && xs.len() == ys.len() &&
                xs.iter().all(|(key, ls, l)| {
                    let Some((_, rs, r)) = ys.iter().find(|a| a.0 == *key) else { return false };
                    if ls.len() != rs.len() { return false; }
                    let depth = bound.len();
                    bound.extend(ls.iter().zip(rs).map(|(l, r)| (l.as_str(), r.as_str())));
                    let equal = under(l, r, bound);
                    bound.truncate(depth);
                    equal
                }),
            _ => false,
        }
    }

    fn args<'a>(xs: &'a [Value], ys: &'a [Value], bound: &mut Vec<(&'a str, &'a str)>) -> bool {
        xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| under(x, y, bound))
    }

    under(a, b, &mut Vec::new())
}

/// Family, parameter count, and the type parameter of each stored field.
type FamilySpec = (&'static str, usize, &'static [(&'static str, &'static [usize])]);
const FAMILIES: [FamilySpec; 4] = [
    ("Option", 1, &[("None", &[]), ("Some", &[0])]),
    ("Result", 2, &[("Ok", &[0]), ("Err", &[1])]),
    ("Eq", 2, &[("Refl", &[])]),
    ("Bool", 0, &[("True", &[]), ("False", &[])]),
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
            if self.peek() != "}" {
                self.expect(";")?;
            }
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
            Expr::Num(site.text.parse::<u8>().map_err(|_| site.error("byte expected"))?)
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
            let result = self.application()?;
            self.expect("=")?;
            return Ok(Expr::Lam(Rc::new(Lambda { params, result, body: self.expr()? })));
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
        if family_of(&arms).is_none() {
            return Err(open.error("arms do not cover one family"));
        }
        Ok(Expr::Match(Box::new(scrutinee), motive, arms))
    }
}

struct Machine {
    keep_arms: bool,
    fresh: u32,
    types: Vec<(String, Value)>, // the declared type of each neutral parameter
    records: BTreeSet<Vec<String>>,
}

fn family_of(arms: &[(impl AsRef<str>, Vec<String>, impl Sized)]) -> Option<&'static FamilySpec> {
    FAMILIES.iter().find(|(_, _, ctors)| {
        ctors.len() == arms.len() && ctors.iter().all(|(key, fields)| {
            arms.iter().any(|a| a.0.as_ref() == *key && a.1.len() == fields.len())
        })
    })
}

// A successful round trip can leave entire error branches untested.
fn runtime_type(v: &Value, scope: &mut Env) -> Run<Value> {
    use Value::*;
    let byte = || Neutral("U8".into());
    match v {
        Neutral(n) if n == "unit" => Ok(Neutral("Unit".into())),
        Neutral(n) => scope.iter().rev().find(|(x, _)| x == n).map(|p| p.1.clone())
            .ok_or_else(|| format!("unknown runtime variable {n}")),
        Num(_) => Ok(byte()),
        SameByte(WireInputs::Transparent, args) if args.len() == 2 => {
            for x in args {
                if !agrees(&runtime_type(x, scope)?, &byte()) {
                    return Err("sameByte needs two bytes".into());
                }
            }
            Ok(Family("Bool", vec![]))
        }
        Record(false, fields) => {
            let mut types = Vec::new();
            for (name, x) in fields {
                types.push((name.clone(), runtime_type(x, scope)?));
            }
            Ok(Record(true, types))
        }
        Proj(r, key) => {
            let Record(true, fields) = runtime_type(r, scope)? else { return Err("expected a record".into()) };
            fields.into_iter().find(|(k, _)| k == key).map(|p| p.1).ok_or_else(|| format!("no field {key}"))
        }
        Ctor(f, c, args) => {
            let Some((_, n, cases)) = FAMILIES.iter().find(|a| a.0 == *f && a.0 != "Eq") else {
                return Err("unexpected proof in runtime code".into());
            };
            let (_, fields) = cases.iter().find(|a| a.0 == *c).ok_or("unknown constructor")?;
            if args.len() != n + fields.len() {
                return Err(format!("wrong arity for {f}.{c}"));
            }
            let (params, values) = args.split_at(*n);
            if !params.iter().all(runtime_carrier) { return Err(format!("invalid type argument to {f}.{c}")); }
            for (field, &i) in values.iter().zip(*fields) {
                if !agrees(&runtime_type(field, scope)?, &params[i]) {
                    return Err(format!("wrong field type for {f}.{c}"));
                }
            }
            Ok(Family(f, params.to_vec()))
        }
        Match(s, arms) => {
            let Family(f, params) = runtime_type(s, scope)? else { return Err("expected an enum".into()) };
            let (name, n, cases) = family_of(arms).ok_or("arms do not cover one family")?;
            if *name != f || *n != params.len() { return Err(format!("arms do not match {f}")); }
            let mut result = None;
            for (key, binders, body) in arms {
                let (_, fields) = cases.iter().find(|a| a.0 == *key).ok_or("unknown constructor")?;
                let base = scope.len();
                for (b, &i) in binders.iter().zip(*fields) {
                    scope.push((b.clone(), params[i].clone()));
                }
                let arm = runtime_type(body, scope);
                scope.truncate(base);
                let ty = arm?;
                if result.as_ref().is_some_and(|t| !agrees(t, &ty)) {
                    return Err(format!("inconsistent result types in {f} match"));
                }
                result = Some(ty);
            }
            result.ok_or("empty match".into())
        }
        _ => Err("expected a runtime value".into()),
    }
}

fn runtime_carrier(v: &Value) -> bool {
    match v {
        Value::Neutral(n) => matches!(n.as_str(), "U8" | "Unit"),
        Value::Family(f, args) => FAMILIES.iter().any(|a| a.0 == *f && a.0 != "Eq" && a.1 == args.len())
            && args.iter().all(runtime_carrier),
        Value::Record(true, fields) => fields.iter().all(|(_, t)| runtime_carrier(t)),
        _ => false,
    }
}

fn unary(f: &Value) -> Run<(&Lambda, &Env)> {
    let Value::Closure(lambda, env, args) = f else { return Err("expected an exported function".into()) };
    if lambda.params.len() != 1 || !args.is_empty() {
        return Err("expected a one-argument definition".into());
    }
    Ok((lambda, env))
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
            Value::SameByte(inputs, mut args) => {
                args.push(a);
                match args[..] {
                    [Value::Num(x), Value::Num(y)] if inputs == WireInputs::Transparent => Value::Ctor("Bool", if x == y { "True" } else { "False" }, vec![]),
                    _ => Value::SameByte(inputs, args),
                }
            }
            other => return Err(format!("{other:?} is not a function")),
        })
    }

    fn eval_mode(&mut self, e: &Expr, env: &Env, keep_arms: bool) -> Run<Value> {
        let saved = std::mem::replace(&mut self.keep_arms, keep_arms);
        let v = self.eval(e, env);
        self.keep_arms = saved;
        v
    }

    fn eval(&mut self, e: &Expr, env: &Env) -> Run<Value> {
        Ok(match e {
            Expr::Var(name) => env.iter().rev().find(|b| b.0 == *name).ok_or(format!("unknown name {name}"))?.1.clone(),
            Expr::Num(n) => Value::Num(*n),
            Expr::Universe => Value::Universe,
            Expr::App(f, a) => {
                // The extra pass checks first-order operands. Function and type positions still reduce.
                let f = match self.eval(f, env)? {
                    Value::Match(..) | Value::Proj(..) if self.keep_arms => self.eval_mode(f, env, false)?,
                    value => value,
                };
                let keep = self.keep_arms && match &f {
                    Value::Ctor(family, _, args) =>
                        FAMILIES.iter().any(|a| a.0 == *family && args.len() >= a.1),
                    Value::Family(..) => false,
                    Value::Closure(l, _, args) =>
                        !matches!(l.params.get(args.len()), Some((_, Expr::Universe))),
                    _ => true,
                };
                let a = self.eval_mode(a, env, keep)?;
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
                Value::Neutral(n) if self.keep_arms => Value::Proj(Box::new(Value::Neutral(n)), key.clone()),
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
                let (head, params, cases) = family_of(arms).ok_or("arms do not cover one family")?;
                if let (Value::Ctor(family, ctor, args), false) = (&value, self.keep_arms) {
                    if head != family {
                        return Err(format!("arms do not match family {family}"));
                    }
                    let arm = arms.iter().find(|a| a.0 == *ctor).ok_or("unknown constructor")?;
                    if args.len() != params + arm.1.len() {
                        return Err(format!("wrong number of arguments to {family}.{ctor}"));
                    }
                    let mut scope = env.clone();
                    scope.extend(arm.1.iter().cloned().zip(args[*params..].iter().cloned()));
                    return self.eval(&arm.2, &scope);
                }
                let mut stuck = Vec::new();
                for (ctor, binders, body) in arms {
                    let ctor = cases.iter().find(|c| c.0 == ctor).ok_or("unknown constructor")?.0;
                    let fresh: Vec<Value> = binders.iter().map(|b| self.neutral(b)).collect();
                    let mut scope = env.clone();
                    scope.extend(binders.iter().cloned().zip(fresh.iter().cloned()));
                    let result = self.eval(body, &scope)?;
                    if let Some(motive) = motive {
                        // Refine the scrutinee to this constructor and check the arm at its claim.
                        let Value::Neutral(var) = &value else { return Err("a motive needs a variable scrutinee".into()) };
                        let Some((_, Value::Family(declared, targs))) = self.types.iter().find(|t| t.0 == *var).cloned() else {
                            return Err(format!("{var} has no declared family"));
                        };
                        if declared != *head {
                            return Err(format!("arms do not match family {declared}"));
                        }
                        let mut args = targs;
                        args.extend(fresh);
                        let motive = self.eval(motive, env)?;
                        let claim = self.apply(motive, Value::Ctor(head, ctor, args))?;
                        let Value::Family("Eq", sides) = &claim else { return Err("the claim is not an equality".into()) };
                        let [ty, left, right] = &sides[..] else { return Err("equality needs a type and two endpoints".into()) };
                        let proof = Value::Ctor("Eq", "Refl", vec![ty.clone(), left.clone()]);
                        if !agrees(left, right) || !agrees(&result, &proof) {
                            return Err(format!("arm {ctor} does not prove its claim"));
                        }
                    } else {
                        let names = fresh.iter().map(|v| match v { Value::Neutral(n) => n.clone(), _ => unreachable!() }).collect();
                        stuck.push((ctor, names, result));
                    }
                }
                if motive.is_some() { Value::StuckProof } else { Value::Match(Box::new(value), stuck) }
            }
        })
    }

    /// Evaluate the annotation and body under the same fresh parameters.
    fn open(&mut self, lambda: &Lambda, env: &Env, keep_arms: bool) -> Run<(Env, Value, Value)> {
        let (mut scope, mut params) = (env.clone(), Vec::new());
        for (name, annotation) in &lambda.params {
            let ty = self.eval(annotation, &scope)?;
            let Value::Neutral(fresh) = self.neutral(name) else { unreachable!() };
            self.types.push((fresh.clone(), ty.clone()));
            scope.push((name.clone(), Value::Neutral(fresh.clone())));
            params.push((fresh, ty));
        }
        Ok((params, self.eval(&lambda.result, &scope)?, self.eval_mode(&lambda.body, &scope, keep_arms)?))
    }

    // Check the adapter's claim independently of the source's choice of Law.
    fn check_round_trip(&mut self, encode: &Value, decode: &Value, proof: &Value,
                        byte: &Value, input: &Value, out: &Value) -> Run<()> {
        let (lambda, env) = unary(proof)?;
        let (name, domain) = &lambda.params[0];
        if !agrees(&self.eval(domain, env)?, input) {
            return Err("wrong roundTrip domain".into());
        }
        let Expr::Match(subject, Some(motive), _) = &lambda.body else {
            return Err("expected an annotated roundTrip match".into());
        };
        if **subject != Expr::Var(name.clone()) {
            return Err("roundTrip must match its argument".into());
        }
        for x in [
            self.neutral("x"),
            Value::Ctor("Option", "None", vec![byte.clone()]),
            Value::Ctor("Option", "Some", vec![byte.clone(), self.neutral("b")]),
        ] {
            let mut scope = env.clone();
            scope.push((name.clone(), x.clone()));
            let annotation = self.eval(&lambda.result, &scope)?;
            let law = self.eval(motive, &scope)?;
            let claim = self.apply(law, x.clone())?;
            let encoded = self.apply(encode.clone(), x.clone())?;
            let decoded = self.apply(decode.clone(), encoded)?;
            let ok = Value::Ctor("Result", "Ok", vec![input.clone(), Value::Neutral("Unit".into()), x.clone()]);
            let expected = Value::Family("Eq", vec![out.clone(), decoded.clone(), ok.clone()]);
            if !agrees(&annotation, &expected) || !agrees(&claim, &expected) {
                return Err("the exported claim differs from the requested round trip".into());
            }
            if let Value::Ctor(..) = x {
                let witness = Value::Ctor("Eq", "Refl", vec![out.clone(), ok.clone()]);
                if !agrees(&decoded, &ok) || !agrees(&self.apply(proof.clone(), x)?, &witness) {
                    return Err("the witness does not prove the requested round trip".into());
                }
            }
        }
        Ok(())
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
                let (_, n, _) = FAMILIES.iter().find(|f| f.0 == *family).ok_or("unknown family")?;
                let (types, fields) = args.split_at(*n);
                let name = format!("{family}::<{}>::{ctor}", list(self, types)?);
                if fields.is_empty() { name } else { format!("{name}({})", list(self, fields)?) }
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
            Value::SameByte(WireInputs::Transparent, args) if args.len() == 2 => format!("u8::eq(&{}, &{})", self.rust(&args[0])?, self.rust(&args[1])?),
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

fn translate(source: &str, opaque: bool) -> Run<String> {
    translate_with(source, |key| match key {
        "wireInputs" if opaque => Ok(WireInputs::Opaque),
        "wireInputs" => Ok(WireInputs::Transparent),
        _ => Err(format!("missing root field {key}")),
    })
}

fn translate_with(source: &str, resolve: impl FnOnce(&str) -> Run<WireInputs>) -> Run<String> {
    let located = |e: reader_tokens::Diagnostic| format!("bytes {:?}: {}", e.range, e.message);
    let tokens = tokens(source).map_err(located)?;
    let mut p = Parser { rest: &tokens, end: source.len() };
    for t in ["&", "{", "...", "}", "=", "."] {
        p.expect(t).map_err(located)?;
    }
    let key = p.word().map_err(located)?;
    p.expect(";").map_err(located)?;
    let inputs = resolve(key.text)?;
    let mut env: Env = ["U8", "Unit", "unit"].map(|n| (n.to_string(), Value::Neutral(n.into()))).into();
    env.extend(["Option", "Result", "Eq"].map(|n| (n.to_string(), Value::Family(n, vec![]))));
    env.push(("sameByte".into(), Value::SameByte(inputs, vec![])));
    let mut m = Machine { keep_arms: false, fresh: 0, types: vec![], records: BTreeSet::new() };
    while p.rest.get(1).is_some_and(|t| t.text == "=") {
        let name = p.word().map_err(located)?;
        if env.iter().any(|b| b.0 == name.text) {
            return Err(located(name.error("duplicate binding")));
        }
        p.expect("=").map_err(located)?;
        let e = p.expr().map_err(located)?;
        p.expect(";").map_err(located)?;
        if let Expr::Lam(lambda) = &e {
            m.open(lambda, &env, false).map_err(|e| format!("{}: {e}", name.text))?;
        }
        let v = m.eval(&e, &env).map_err(|e| format!("{}: {e}", name.text))?;
        env.push((name.text.into(), v));
    }
    let returned = p.expr().map_err(located)?;
    if !p.rest.is_empty() {
        return Err(located(p.current().error("unexpected trailing token")));
    }
    let Value::Record(false, exports) = m.eval(&returned, &env)? else { return Err("the unit must return a record".into()) };
    if !exports.iter().map(|(key, _)| key.as_str()).eq(["decode", "encode", "roundTrip"]) {
        return Err("expected decode, encode and roundTrip".into());
    }
    let (decode, encode, proof) = (&exports[0].1, &exports[1].1, &exports[2].1);
    let byte = Value::Neutral("U8".into());
    let input = Value::Family("Option", vec![byte.clone()]);
    let out = Value::Family("Result", vec![input.clone(), Value::Neutral("Unit".into())]);
    let wire = Value::Record(true, vec![("payload".into(), byte.clone()), ("tag".into(), byte.clone())]);
    m.check_round_trip(encode, decode, proof, &byte, &input, &out)?;
    let mut code = String::new();
    // The second pass must not change the fresh names used for either emitted function.
    for keep_arms in [false, true] {
        for (key, f, domain, result) in [("encode", encode, &input, &wire), ("decode", decode, &wire, &out)] {
            let (lambda, env) = unary(f)?;
            let (mut params, annotation, body) = m.open(lambda, env, keep_arms).map_err(|e| format!("{key}: {e}"))?;
            if !agrees(&params[0].1, domain) || !agrees(&annotation, result) {
                return Err(format!("wrong {key} signature"));
            }
            let actual = runtime_type(&body, &mut params).map_err(|e| format!("{key}: {e}"))?;
            if !agrees(&actual, result) { return Err(format!("wrong {key} result")); }
            if keep_arms { continue; }
            let name = &params[0].0;
            code += &format!("fn {key}({name}: {}) -> {} {{ {} }}\n", m.rust(domain)?, m.rust(result)?, m.rust(&body)?);
        }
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
    fn same_encoder_under_fresh_binders() {
        let source = SOURCE.replace("Law =", r"copy = \ (y : MaybeByte) -> Wire = ^ y {
    Some(byte) => &{ payload = byte; tag = 1; };
    None => &{ tag = 0; payload = 0; };
};
Law =").replace("decode (encode x)", "decode (copy x)");
        assert!(source.contains("decode (copy x)"));
        translate(&source, false).unwrap();
    }

    #[test]
    fn the_claim_still_needs_the_same_decoder() {
        let source = SOURCE.replace("Law =", r"other = \ (v : Wire) -> Out = ^ (sameByte v.tag 0) {
    False => ^ (sameByte v.tag 1) {
        False => invalid;
        True => ok (some v.payload);
    };
    True => ^ (sameByte v.payload 0) {
        False => invalid;
        True => ok none;
    };
};
Law =").replace("decode (encode x)", "other (encode x)");
        translate(&source, false).unwrap();
        let weaker = source.replace("False => invalid;\n        True => ok (some v.payload);",
                                    "False => ok none;\n        True => ok (some v.payload);");
        assert!(translate(&weaker, false).unwrap_err().contains("exported claim"));
    }

    #[test]
    fn unused_computation_does_not_change_a_claim() {
        let source = SOURCE.replace("Law =", r"second = \ (a : Wire) (b : Wire) -> Wire = b;
Law =").replace("decode (encode x)", "decode (second (encode x) (encode x))");
        assert!(source.contains("decode (second"));
        translate(&source, false).unwrap();
    }

    #[test]
    fn a_second_match_keeps_its_own_binder() {
        let body = "Some(b) => &{ tag = 1; payload = b; };";
        let nested = r"Some(b) => ^ x {
        None => &{ tag = 0; payload = 0; };
        Some(_inner) => &{ tag = 1; payload = b; };
    };";
        let source = SOURCE.replace(body, nested);
        let copy = r"copy = \ (y : MaybeByte) -> Wire = ^ y {
    None => &{ tag = 0; payload = 0; };
    Some(outer) => ^ y {
        Some(inner) => &{ tag = 1; payload = outer; };
        None => &{ tag = 0; payload = 0; };
    };
};
Law =";
        let source = source.replace("Law =", copy).replace("decode (encode x)", "decode (copy x)");
        translate(&source, false).unwrap();
        let captured = source.replace("payload = outer;", "payload = inner;");
        assert!(translate(&captured, false).unwrap_err().contains("exported claim"));
    }

    #[test]
    fn branch_binders_do_not_capture_free_variables() {
        use Value::*;
        let variable = |s: &str| Neutral(s.into());
        let arm = |binder: &str, byte: &str| Match(Box::new(variable("x")), vec![
            ("None", vec![], Num(0)),
            ("Some", vec![binder.into()], variable(byte)),
        ]);
        assert!(agrees(&arm("i", "b"), &arm("j", "b")));
        assert!(!agrees(&arm("i", "b"), &arm("j", "c")));
        assert!(!agrees(&arm("b", "b"), &arm("j", "b")));
        assert!(!agrees(&arm("j", "b"), &arm("b", "b")));
    }

    #[test]
    fn first_order_comparison_excludes_functions_and_stuck_proofs() {
        let id = Value::Closure(Rc::new(Lambda {
            params: vec![("x".into(), Expr::Var("U8".into()))],
            result: Expr::Var("U8".into()),
            body: Expr::Var("x".into()),
        }), vec![], vec![]);
        for v in [id, Value::SameByte(WireInputs::Transparent, vec![Value::Num(1)]), Value::StuckProof] {
            assert!(!agrees(&v, &v));
        }
    }

    #[test]
    fn record_separators() {
        let original = translate(SOURCE, false).unwrap();
        let short = SOURCE.replace("; }", " }");
        assert_ne!(short, SOURCE);
        assert_eq!(translate(&short, false).unwrap(), original);
        assert!(changed("tag : U8;", "tag : U8").is_err());
        assert!(changed("tag = 1;", "tag = 1").is_err());
        assert!(changed("payload = b; };", "payload = b }").is_err());
    }

    #[test]
    fn the_root_selects_the_comparison() {
        use std::collections::BTreeMap;
        use WireInputs::{Opaque, Transparent};

        let expected = translate(SOURCE, false).unwrap();
        let alias = SOURCE.replace(".wireInputs;", ".api;");
        let absent = SOURCE.replace(".wireInputs;", ".missing;");
        let resident = BTreeMap::from([(1, Opaque), (2, Transparent)]);
        let read = |source: &str, revision| {
            let bindings = BTreeMap::from([("api", 2), ("wireInputs", revision), ("unused", 3)]);
            translate_with(source, |key| {
                let selected = bindings.get(key).ok_or_else(|| format!("missing root field {key}"))?;
                resident.get(selected).copied().ok_or_else(|| format!("unavailable {key} revision {selected}"))
            })
        };

        assert_eq!(read(SOURCE, 2).unwrap(), expected);
        assert_eq!(read(SOURCE, 1), translate(SOURCE, true));
        assert_eq!(read(&alias, 1).unwrap(), expected);
        assert_eq!(read(SOURCE, 3).unwrap_err(), "unavailable wireInputs revision 3");
        assert_eq!(read(&absent, 2).unwrap_err(), "missing root field missing");
        assert_eq!(read(SOURCE, 2).unwrap(), expected);
    }

    #[test]
    fn the_proof_follows_the_transparent_comparison() {
        let code = translate(SOURCE, false).unwrap();
        assert!(code.contains("fn encode(") && code.contains("fn decode("));
        assert!(translate(SOURCE, true).unwrap_err().contains("roundTrip: arm None does not prove its claim"));
    }

    #[test]
    fn the_caller_chooses_the_theorem() {
        for (from, to) in [
            ("roundTrip = roundTrip;", "roundTrip = encode;"),
            ("-> Law x =", "-> Unit ="),
            ("-> Law x =", "-> Law none ="),
            ("tag = 1;", "tag = 256;"),
            ("Some(b) => &{", "Some => &{"),
            ("Some(b) => &{", "Some() => &{"),
            ("encode = encode; decode = decode;", "encode = decode; decode = encode;"),
            ("decode = decode;", "decode = decode; extra = decode;"),
            ("-> Wire =", "-> Unit ="),
            ("-> Out =", "-> Unit ="),
            ("roundTrip = roundTrip;", "roundTrip = roundTrip; roundTrip = encode;"),
            ("Eq Out (decode (encode x)) (ok x)", "Eq Out"),
            ("^ x : Law {", "^ x {"),
            ("^ x {", "^ Option.Some {"),
            ("^ x {", "^ some {"),
        ] {
            assert!(changed(from, to).is_err(), "accepted {to}");
        }
        let tautology = SOURCE.replace("(decode (encode x)) (ok x)", "(ok x) (ok x)");
        // The constructor cases still agree. At a fresh x, the claims differ.
        assert!(translate(&tautology, false).unwrap_err().contains("exported claim"));
        let broken = tautology.replace("tag = 1;", "tag = 2;");
        assert!(translate(&broken, false).unwrap_err().contains("requested round trip"));
    }

    #[test]
    fn motives_and_exports_follow_their_bindings() {
        let law_alias = SOURCE.replace("roundTrip = \\", "alias = Law;\nroundTrip = \\")
                              .replace("^ x : Law {", "^ x : alias {");
        assert!(law_alias.contains("alias = Law;"));
        assert!(translate(&law_alias, false).is_ok());
        let other = law_alias.replace("alias = Law;", r"alias = \ (x : MaybeByte) -> $ { 0 } = Eq Out (ok x) (ok x);");
        assert!(translate(&other, false).unwrap_err().contains("exported claim"));
        let alias = "other = encode;\n&{ encode = other;";
        assert!(changed("&{ encode = encode;", alias).is_ok());
        let wrong = r"other = \ (x : MaybeByte) -> Wire = &{ tag = 2; payload = 0; };
&{ encode = other;";
        assert!(changed("&{ encode = encode;", wrong).unwrap_err().contains("requested round trip"));
    }

    #[test]
    fn check_residual_arms_before_emission() {
        for expr in [
            "7",
            "Result.Err U8 Unit unit",
            "Result.Err MaybeByte Unit Unit",
            "Result.Err U8 U8 unit",
            "ok (Option.None unit)",
            "ok Option.None",
            "Result.Err MaybeByte Unit 7",
            "Result.Err MaybeByte Unit",
            "ok (Option.None Unit)",
            "^ 0 { None => invalid; Some(b) => ok (some b); }",
            "^ (sameByte w.tag unit) { True => invalid; False => invalid; }",
            "^ (sameByte w.tag 0) { None => invalid; Some(b) => ok (some b); }",
        ] {
            let replacement = format!("False => {expr};");
            let error = changed("False => invalid;", &replacement).unwrap_err();
            assert!(error.contains("decode"), "{expr}: {error}");
        }
        let extra = SOURCE.replace("tag = ", "extra = 2; tag = ");
        assert!(translate(&extra, false).unwrap_err().contains("encode"));
        assert!(changed("False => invalid;", "False => ^ (sameByte w.tag 0) {
            True => invalid; False => ok none; };").is_ok());
    }

    #[test]
    fn inner_match_uses_its_own_parameters() {
        let nested = r"False => ^ (^ (sameByte w.payload 0) {
            True => Result.Err U8 U8 0;
            False => Result.Ok U8 U8 1;
        }) {
            Ok(v) => ok (some v);
            Err(e) => ok (some e);
        };";
        changed("False => invalid;", nested).unwrap();
        let bad = nested.replace("U8 U8", "U8 Unit").replace("Unit 0", "Unit unit");
        assert!(changed("False => invalid;", &bad).unwrap_err().contains("wrong field type for Option.Some"));
    }

    #[test]
    fn check_unselected_arms_without_changing_the_output() {
        let original = translate(SOURCE, false).unwrap();
        let padding = |e| changed("False => invalid;", &format!("False => {e};"));
        let good = "^ (sameByte 0 0) { True => invalid; False => ok none; }";
        assert_eq!(padding(good).unwrap(), original);
        for expr in [
            "^ (sameByte 0 0) { True => invalid; False => 7; }",
            "^ (sameByte 0 1) { True => 7; False => invalid; }",
            "^ (sameByte 0 0) { True => invalid; False => unknown; }",
            "^ (Option.Some Unit 3) { None => invalid; Some(_b) => invalid; }",
        ] {
            assert!(padding(expr).unwrap_err().contains("decode"));
        }
        let helper = SOURCE.replacen("encode =", r"pick = \ (o : MaybeByte) -> U8 = ^ o {
    None => 0; Some(_b) => unit;
};
encode =", 1).replacen("payload = 0;", "payload = pick none;", 1);
        assert!(translate(&helper, false).unwrap_err().contains("encode"));
    }

    #[test]
    fn computed_types_and_functions_still_reduce() {
        for expr in [
            "(^ (sameByte 0 0) { True => ok; False => ok; }) none",
            "Result.Err MaybeByte (^ (sameByte 0 0) { True => Unit; False => Unit; }) unit",
            "^ (Option.Some Wire w) { None => invalid; Some(r) => ok (some r.payload); }",
        ] {
            changed("False => invalid;", &format!("False => {expr};")).unwrap();
        }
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
