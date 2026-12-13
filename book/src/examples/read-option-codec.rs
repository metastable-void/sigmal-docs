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
    Closure(Rc<Lambda>, Env, usize), // captured bindings and index of the next parameter
    SameByte(WireInputs, Vec<Value>),
    Proj(Box<Value>, String),
    Match(Box<Value>, Vec<(&'static str, Vec<String>, Value)>),
    // The checking pass can carry a type without choosing a runtime value.
    CheckedValue(Box<Value>),
    // A bare numeral waiting for a common arm type in the checking pass.
    PendingNumber,
    ConstructorType(Box<Value>, Box<Value>),
    StuckProof(Box<Value>), // A checked match carries its claim at the original scrutinee.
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
            (ConstructorType(a, b), ConstructorType(x, y)) => under(a, x, bound) && under(b, y, bound),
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
            self.expect("{")?;
            self.integer(0)?;
            self.expect("}")?;
            Expr::Universe
        } else if self.eat("&") {
            self.expect("{")?;
            let is_type = self.rest.get(1).is_some_and(|t| t.text == ":");
            self.fields(is_type)?
        } else if site.text.starts_with(|c: char| c.is_ascii_digit()) {
            Expr::Num(self.integer(u8::MAX.into())? as u8)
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
            if params.is_empty() { return Err(self.current().error("lambda needs a parameter")); }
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

#[derive(Default)]
struct Machine {
    keep_arms: bool,
    fresh: u32,
    types: Env, // types of fresh parameters and pattern variables
    records: BTreeSet<Vec<String>>,
}

fn family_of(arms: &[(impl AsRef<str>, Vec<String>, impl Sized)]) -> Option<&'static FamilySpec> {
    FAMILIES.iter().find(|(_, _, ctors)| {
        ctors.len() == arms.len() && ctors.iter().all(|(key, fields)| {
            arms.iter().any(|a| a.0.as_ref() == *key && a.1.len() == fields.len())
        })
    })
}

fn match_params(s: &Value, m: &mut Machine, head: &str, n: usize) -> Run<Vec<Value>> {
    let Value::Family(f, params) = runtime_type(s, m)? else { return Err("expected an enum".into()) };
    if head != f || n != params.len() { return Err(format!("arms do not match {f}")); }
    Ok(params)
}

fn bind_fields(scope: &mut Env, names: &[String], fields: &[usize], params: &[Value]) {
    scope.extend(names.iter().cloned().zip(fields.iter().map(|&i| params[i].clone())));
}

fn merge_arm_types(left: &mut Value, right: &Value) -> bool {
    use Value::*;
    match (left, right) {
        (PendingNumber, PendingNumber) => true,
        (slot @ PendingNumber, Neutral(n)) if n == "U8" => { *slot = right.clone(); true }
        (Neutral(n), PendingNumber) if n == "U8" => true,
        (Record(true, xs), Record(true, ys)) => xs.len() == ys.len() &&
            xs.iter_mut().zip(ys).all(|((x, a), (y, b))| x == y && merge_arm_types(a, b)),
        (a, b) => agrees(a, b),
    }
}

fn require_number_types(ty: &Value) -> Run<()> {
    match ty {
        Value::PendingNumber => Err("this reader needs an expected byte type for a numeral".into()),
        Value::Record(true, fields) => fields.iter().try_for_each(|(_, t)| require_number_types(t)),
        _ => Ok(()),
    }
}

// A successful round trip can leave entire error branches untested.
fn runtime_type(v: &Value, m: &mut Machine) -> Run<Value> {
    use Value::*;
    match v {
        _ if m.keep_arms && runtime_carrier(v, &m.types) => Ok(Universe),
        Family(_, _) if m.keep_arms => Err("expected a fully applied data type".into()),
        Neutral(n) if n == "unit" => Ok(Neutral("Unit".into())),
        Neutral(n) => m.types.iter().rev().find(|(x, _)| x == n).map(|p| p.1.clone())
            .ok_or_else(|| format!("unknown runtime variable {n}")),
        Num(_) => Ok(Neutral("U8".into())),
        SameByte(_, args) if args.len() == 2 => Ok(Family("Bool", vec![])),
        Record(false, fields) => {
            let mut types = Vec::new();
            for (name, x) in fields {
                types.push((name.clone(), runtime_type(x, m)?));
            }
            Ok(Record(true, types))
        }
        Proj(r, key) => {
            let Record(true, fields) = runtime_type(r, m)? else { return Err("expected a record".into()) };
            let (_, field) = fields.into_iter().find(|(k, _)| k == key).ok_or_else(|| format!("no field {key}"))?;
            require_number_types(&field)?;
            Ok(field)
        }
        CheckedValue(result) => Ok((**result).clone()),
        Ctor(f, c, args) => {
            let Some((_, n, cases)) = FAMILIES.iter().find(|a| a.0 == *f && a.0 != "Eq") else {
                return Err("unexpected proof in runtime code".into());
            };
            let (_, fields) = cases.iter().find(|a| a.0 == *c).ok_or("unknown constructor")?;
            let (params, values) = args.split_at_checked(*n).ok_or_else(|| format!("wrong arity for {f}.{c}"))?;
            if !params.iter().all(|t| runtime_carrier(t, &m.types)) { return Err(format!("invalid type argument to {f}.{c}")); }
            let result = Family(f, params.to_vec());
            if let (true, [i], []) = (m.keep_arms, *fields, values) {
                return Ok(ConstructorType(Box::new(params[*i].clone()), Box::new(result)));
            }
            if values.len() != fields.len() { return Err(format!("wrong arity for {f}.{c}")); }
            for (field, &i) in values.iter().zip(*fields) {
                if !agrees(&runtime_type(field, m)?, &params[i]) {
                    return Err(format!("wrong field type for {f}.{c}"));
                }
            }
            Ok(result)
        }
        Match(s, arms) => {
            let (f, n, cases) = family_of(arms).ok_or("arms do not cover one family")?;
            let params = match_params(s, m, f, *n)?;
            let mut result = None;
            for (key, binders, body) in arms {
                let (_, fields) = cases.iter().find(|a| a.0 == *key).ok_or("unknown constructor")?;
                let base = m.types.len();
                bind_fields(&mut m.types, binders, fields, &params);
                let arm = runtime_type(body, m);
                m.types.truncate(base);
                let ty = arm?;
                if let Some(prev) = &mut result {
                    if !merge_arm_types(prev, &ty) {
                        return Err(format!("inconsistent result types in {f} match at {key}"));
                    }
                } else {
                    result = Some(ty);
                }
            }
            result.ok_or("empty match".into())
        }
        _ => Err("expected a runtime value".into()),
    }
}

fn has_all_parameters(family: &str, args: &[Value]) -> bool {
    FAMILIES.iter().any(|t| t.0 == family && args.len() >= t.1)
}

fn runtime_carrier(v: &Value, scope: &Env) -> bool {
    match v {
        Value::Neutral(n) => matches!(n.as_str(), "U8" | "Unit")
            || scope.iter().any(|(x, ty)| x == n && matches!(ty, Value::Universe)),
        Value::Family(f, args) => FAMILIES.iter().any(|a| a.0 == *f && a.0 != "Eq" && a.1 == args.len())
            && args.iter().all(|t| runtime_carrier(t, scope)),
        Value::Record(true, fields) => fields.iter().all(|(_, t)| runtime_carrier(t, scope)),
        _ => false,
    }
}

fn equality_type(v: &Value) -> Run<bool> {
    let Value::Family("Eq", args) = v else { return Ok(false) };
    if args.len() != 3 { return Err("equality needs a type and two endpoints".into()); }
    Ok(true)
}

fn proves_by_refl(proof: &Value, claim: &Value) -> bool {
    let (Value::Ctor("Eq", "Refl", args), Value::Family("Eq", sides)) = (proof, claim) else { return false };
    matches!((&args[..], &sides[..]), ([carrier, x], [ty, left, right])
        if agrees(ty, carrier) && agrees(left, x) && agrees(right, x))
}

fn unary(f: &Value) -> Run<(&Lambda, &Env)> {
    let Value::Closure(lambda, env, next) = f else { return Err("expected an exported function".into()) };
    if lambda.params.len() != 1 || *next != 0 {
        return Err("expected a one-argument definition".into());
    }
    Ok((lambda, env))
}

impl Machine {
    fn fresh_name(&mut self, name: &str) -> String {
        self.fresh += 1;
        format!("{name}_{}", self.fresh)
    }

    fn check_value(&mut self, v: &Value, expected: &Value, role: &str) -> Run<()> {
        if equality_type(expected)? {
            let proves = match v {
                Value::StuckProof(claim) => agrees(expected, claim),
                Value::Neutral(_) => agrees(expected, &runtime_type(v, self)?),
                _ => proves_by_refl(v, expected),
            };
            if !proves { return Err(format!("wrong equality proof for {role}")); }
            return Ok(());
        }
        if matches!(expected, Value::Universe) && (!self.keep_arms || equality_type(v)?) { return Ok(()); }
        if !agrees(&runtime_type(v, self)?, expected) {
            return Err(format!("wrong {role} type"));
        }
        Ok(())
    }

    // An initializer can group exported helpers or bind a constructor for later application.
    fn check_initializer(&mut self, v: &Value, retained: bool) -> Run<()> {
        use Value::*;
        match v {
            Record(false, fields) => fields.iter().try_for_each(|(_, x)| self.check_initializer(x, retained)),
            Closure(..) | Universe => Ok(()),
            Family(f, args) | Ctor(f, _, args) if *f != "Eq" && !has_all_parameters(f, args) => Ok(()),
            SameByte(_, args) if args.len() < 2 => Ok(()),
            _ => {
                let ty = runtime_type(v, self)?;
                if retained { require_number_types(&ty)?; }
                Ok(())
            }
        }
    }

    fn definition(&mut self, e: &Expr, env: &Env) -> Run<Value> {
        // Only the ordinary evaluation supplies values and names to later definitions.
        let mut check = Machine { keep_arms: true, fresh: self.fresh, ..Machine::default() };
        let kept = check.eval_result(e, env, true)?;
        if !matches!(kept, Value::Family("Eq", _) | Value::Ctor("Eq", ..) | Value::StuckProof(_)) {
            check.check_initializer(&kept, true)?;
        }
        if let Expr::Lam(lambda) = e { self.open(lambda, env)?; }
        self.eval(e, env)
    }

    fn apply(&mut self, f: Value, a: Value) -> Run<Value> {
        Ok(match f {
            Value::Closure(lambda, mut env, next) => {
                let (name, domain) = lambda.params.get(next).ok_or("expected a function parameter")?;
                let ty = self.reduce(domain, &env)?;
                self.check_value(&a, &ty, "argument")?;
                env.push((name.clone(), a));
                if next + 1 < lambda.params.len() {
                    return Ok(Value::Closure(lambda, env, next + 1));
                }
                let result = self.eval(&lambda.body, &env)?;
                let ty = self.reduce(&lambda.result, &env)?;
                self.check_value(&result, &ty, "result")?;
                result
            }
            Value::Family("Eq", args) if args.len() >= 3 => return Err("too many arguments to Eq".into()),
            Value::Ctor("Eq", "Refl", args) if args.len() >= 2 => return Err("too many arguments to Eq.Refl".into()),
            Value::Family(name, mut args) => {
                args.push(a);
                Value::Family(name, args)
            }
            Value::Ctor(family, ctor, mut args) => {
                args.push(a);
                Value::Ctor(family, ctor, args)
            }
            Value::SameByte(inputs, mut args) => {
                self.check_value(&a, &Value::Neutral("U8".into()), "sameByte argument")?;
                args.push(a);
                match args[..] {
                    [Value::Num(x), Value::Num(y)] if inputs == WireInputs::Transparent => Value::Ctor("Bool", if x == y { "True" } else { "False" }, vec![]),
                    _ => Value::SameByte(inputs, args),
                }
            }
            head @ (Value::Match(..) | Value::Proj(..)) if self.keep_arms => {
                let Value::ConstructorType(domain, result) = runtime_type(&head, self)? else {
                    return Err("expected a constructor with its type arguments".into());
                };
                self.check_value(&a, &domain, "argument")?;
                Value::CheckedValue(result)
            }
            Value::Match(..) => return Err("cannot choose a function from an unresolved match".into()),
            other => return Err(format!("{other:?} is not a function")),
        })
    }

    fn reduce(&mut self, e: &Expr, env: &Env) -> Run<Value> {
        let saved = std::mem::take(&mut self.keep_arms);
        let v = self.eval(e, env);
        self.keep_arms = saved;
        v
    }

    fn annotation(&mut self, e: &Expr, env: &Env) -> Run<Value> {
        if self.keep_arms {
            let v = self.eval(e, env)?;
            if !matches!(v, Value::Universe) { self.check_value(&v, &Value::Universe, "annotation")?; }
        }
        self.reduce(e, env)
    }

    // Check every arm, then substitute the reduced argument into dependent results.
    fn checked_argument(&mut self, e: &Expr, env: &Env, ty: &Value, role: &str) -> Run<Value> {
        let value = self.eval(e, env)?;
        self.check_value(&value, ty, role)?;
        self.reduce(e, env)
    }

    fn type_argument(&mut self, e: &Expr, env: &Env) -> Run<Value> {
        let v = self.eval(e, env)?;
        if !self.keep_arms || runtime_carrier(&v, &self.types) { return Ok(v); }
        if !matches!(v, Value::Match(..) | Value::Proj(..)) || !matches!(runtime_type(&v, self)?, Value::Universe) {
            return Err("expected a type argument".into());
        }
        // The caller needs the selected type after every alternative checks.
        self.reduce(e, env)
    }

    fn eval(&mut self, e: &Expr, env: &Env) -> Run<Value> {
        self.eval_result(e, env, false)
    }

    fn eval_result(&mut self, e: &Expr, env: &Env, infer: bool) -> Run<Value> {
        Ok(match e {
            Expr::Var(name) => {
                let (_, v) = env.iter().rev().find(|b| b.0 == *name).ok_or(format!("unknown name {name}"))?;
                // Only the original initializer can still acquire a type from another arm.
                if self.keep_arms && matches!(v, Value::CheckedValue(_) | Value::Match(..) | Value::Record(false, _)) {
                    self.check_initializer(v, true)?;
                }
                v.clone()
            }
            Expr::Num(_) if infer => Value::CheckedValue(Box::new(Value::PendingNumber)),
            Expr::Num(n) => Value::Num(*n),
            Expr::Universe => Value::Universe,
            Expr::App(f, a) => {
                let f = self.eval(f, env)?;
                let a = match &f {
                    Value::Family("Eq", args) | Value::Ctor("Eq", _, args) if self.keep_arms && !args.is_empty() => {
                        self.checked_argument(a, env, &args[0], "equality endpoint")?
                    }
                    Value::Ctor(f, _, args) if !has_all_parameters(f, args) => self.type_argument(a, env)?,
                    Value::Family(..) => self.type_argument(a, env)?,
                    Value::Closure(l, captured, n) if self.keep_arms => {
                        let (_, domain) = l.params.get(*n).ok_or("expected a function parameter")?;
                        match self.reduce(domain, captured)? {
                            Value::Universe => self.type_argument(a, env)?,
                            ty => self.checked_argument(a, env, &ty, "argument")?,
                        }
                    }
                    _ => self.eval(a, env)?,
                };
                self.apply(f, a)?
            }
            Expr::Lam(lambda) => {
                if self.keep_arms { self.open(lambda, env)?; }
                Value::Closure(lambda.clone(), env.clone(), 0)
            }
            Expr::Record(is_type, fields) => {
                // Each field is in scope for the initializers after it.
                let (mut scope, mut out) = (env.clone(), Vec::new());
                for (key, e) in fields {
                    let v = if *is_type { self.type_argument(e, &scope)? } else { self.eval_result(e, &scope, infer)? };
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
            Expr::Proj(e, key) => match self.eval_result(e, env, self.keep_arms)? {
                Value::Record(false, mut fields) => {
                    let i = fields.iter().position(|(k, _)| k == key).ok_or_else(|| format!("no field {key}"))?;
                    let (_, selected) = fields.swap_remove(i);
                    if self.keep_arms {
                        self.check_initializer(&selected, true)?;
                        for (_, other) in fields {
                            self.check_initializer(&other, false)?;
                        }
                    }
                    selected
                }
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
                if motive.is_some() && !matches!(value, Value::Neutral(_)) {
                    return Err("a motive needs a variable scrutinee".into());
                }
                let params = match_params(&value, self, head, *params)?;
                let mut stuck = Vec::new();
                for (ctor, binders, body) in arms {
                    let &(ctor, fields) = cases.iter().find(|c| c.0 == ctor).ok_or("unknown constructor")?;
                    let names: Vec<_> = binders.iter().map(|b| self.fresh_name(b)).collect();
                    let fresh = names.iter().cloned().map(Value::Neutral);
                    let mut scope = env.clone();
                    scope.extend(binders.iter().cloned().zip(fresh.clone()));
                    let base = self.types.len();
                    bind_fields(&mut self.types, &names, fields, &params);
                    let result = self.eval_result(body, &scope, infer)?;
                    if let Some(motive) = motive {
                        // Refine the scrutinee to this constructor and check the arm at its claim.
                        let mut args = params.clone();
                        args.extend(fresh);
                        let motive = self.eval(motive, env)?;
                        let claim = self.apply(motive, Value::Ctor(head, ctor, args))?;
                        if !equality_type(&claim)? { return Err("the claim is not an equality".into()); }
                        if !proves_by_refl(&result, &claim) {
                            return Err(format!("arm {ctor} does not prove its claim"));
                        }
                    } else {
                        stuck.push((ctor, names, result));
                    }
                    self.types.truncate(base);
                }
                if let Some(motive) = motive {
                    let law = self.eval(motive, env)?;
                    let claim = self.apply(law, value)?;
                    if !equality_type(&claim)? { return Err("the claim is not an equality".into()); }
                    Value::StuckProof(Box::new(claim))
                } else {
                    Value::Match(Box::new(value), stuck)
                }
            }
        })
    }

    /// Evaluate the annotation and body under the same fresh parameters.
    fn open(&mut self, lambda: &Lambda, env: &Env) -> Run<(Env, Value, Value)> {
        let (mut scope, mut params) = (env.clone(), Vec::new());
        for (name, annotation) in &lambda.params {
            let ty = self.annotation(annotation, &scope)?;
            let fresh = self.fresh_name(name);
            self.types.push((fresh.clone(), ty.clone()));
            scope.push((name.clone(), Value::Neutral(fresh.clone())));
            params.push((fresh, ty));
        }
        let ty = self.annotation(&lambda.result, &scope)?;
        let body = self.eval(&lambda.body, &scope)?;
        self.check_value(&body, &ty, "result")?;
        Ok((params, ty, body))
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
        let x = self.fresh_name("x");
        let b = self.fresh_name("b");
        self.types.push((x.clone(), input.clone()));
        self.types.push((b.clone(), byte.clone()));
        for x in [
            Value::Neutral(x),
            Value::Ctor("Option", "None", vec![byte.clone()]),
            Value::Ctor("Option", "Some", vec![byte.clone(), Value::Neutral(b)]),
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
    let mut m = Machine::default();
    while p.rest.get(1).is_some_and(|t| t.text == "=") {
        let name = p.word().map_err(located)?;
        if env.iter().any(|b| b.0 == name.text) {
            return Err(located(name.error("duplicate binding")));
        }
        p.expect("=").map_err(located)?;
        let e = p.expr().map_err(located)?;
        p.expect(";").map_err(located)?;
        let v = m.definition(&e, &env).map_err(|e| format!("{}: {e}", name.text))?;
        env.push((name.text.into(), v));
    }
    let returned = p.expr().map_err(located)?;
    if !p.rest.is_empty() {
        return Err(located(p.current().error("unexpected trailing token")));
    }
    let Value::Record(false, exports) = m.definition(&returned, &env)? else { return Err("the unit must return a record".into()) };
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
    for (key, f, domain, result) in [("encode", encode, &input, &wire), ("decode", decode, &wire, &out)] {
        let (lambda, env) = unary(f)?;
        let (params, annotation, body) = m.open(lambda, env).map_err(|e| format!("{key}: {e}"))?;
        if !agrees(&params[0].1, domain) || !agrees(&annotation, result) {
            return Err(format!("wrong {key} signature"));
        }
        let name = &params[0].0;
        code += &format!("fn {key}({name}: {}) -> {} {{ {} }}\n", m.rust(domain)?, m.rust(result)?, m.rust(&body)?);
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
    fn byte_tags_and_universe_zero() {
        let original = translate(SOURCE, false).unwrap();
        assert_eq!(changed("tag = 1", "tag = 0b0_1").unwrap(), original);
        assert_eq!(changed("$ { 0 }", "$ { 0o0 }").unwrap(), original);
        assert_eq!(changed("$ { 0 }", "$ { 0.0 }").unwrap(), original);
        assert!(changed("$ { 0 }", "$ { 0x1 }").is_err());
        for tag in ["1.0", "100e-2", "0.0001E+4"] {
            assert_eq!(changed("tag = 1", &format!("tag = {tag}")).unwrap(), original);
        }
        assert!(changed("tag = 1", "tag = 1.5").unwrap_err().contains("expected an exact integer"));
        for tag in ["0x100", "0x1_0000_0000_0000_0000", "2.56e2"] {
            let error = changed("tag = 0", &format!("tag = {tag}")).unwrap_err();
            assert!(error.contains("exceeds 255"));
        }
    }

    #[test]
    fn byte_uses_cannot_retype_earlier_numerals() {
        let tag = |binding: &str, use_site: &str| translate(&SOURCE
            .replacen("encode =", &format!("{binding}\nencode ="), 1)
            .replace("tag = 1;", &format!("tag = {use_site};")), false);
        for (binding, use_site) in [
            ("one = 1;", "one"),
            ("one = 1.0;", "one"),
            ("r = &{ n = 1; };", "r.n"),
            ("r = ^ (sameByte 0 0) { True => 1; False => 1; };", "r"),
            ("", "(&{ n = 1; }).n"),
            ("", "(^ (some 1) { None => &{ n = 1; }; Some(b) => &{ n = 1; }; }).n"),
        ] {
            let err = tag(binding, use_site).unwrap_err();
            assert!(err.contains("needs an expected byte type"), "{binding} {use_site}: {err}");
        }
        assert!(tag(r"byte = \ (u : Unit) -> U8 = 1.0; one = byte unit;", "one").is_ok());
    }

    #[test]
    fn arms_can_determine_a_byte_type_before_projection() {
        for arms in [
            "Some(n) => &{ x = n; }; None => &{ x = 1.0; };",
            "None => &{ x = 1.0; }; Some(n) => &{ x = n; };",
        ] {
            let expr = format!("tag = (^ (some 1) {{ {arms} }}).x;");
            assert!(changed("tag = 1;", &expr).is_ok());
        }
        let projected = "tag = ^ (some 1) { Some(n) => n; None => (&{ x = 1; }).x; };";
        assert!(changed("tag = 1;", projected).unwrap_err().contains("needs an expected byte type"));
    }

    #[test]
    fn field_references_keep_the_inferred_type() {
        let check = |n| changed("tag = 1;", &format!(
            "tag = (&{{ n = {n}; m = ^ (some 1) {{ Some(b) => b; None => n; }}; }}).m;"));
        for n in ["1", "^ (some 1) { Some(b) => 1; None => 1; }"] {
            assert!(check(n).unwrap_err().contains("needs an expected byte type"));
        }
        assert!(check("^ (some 1) { Some(b) => b; None => 1; }").is_ok());
        let nested = "tag = (^ (some 1) {
            Some(b) => &{ n = b; };
            None => (^ (sameByte 0 0) {
                True => &{ inner = &{ n = 0; }; };
                False => &{ inner = &{ n = 1; }; };
            }).inner;
        }).n;";
        assert!(changed("tag = 1;", nested).unwrap_err().contains("needs an expected byte type"));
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
    fn first_order_comparison_excludes_functions_and_checking_placeholders() {
        let id = Value::Closure(Rc::new(Lambda {
            params: vec![("x".into(), Expr::Var("U8".into()))],
            result: Expr::Var("U8".into()),
            body: Expr::Var("x".into()),
        }), vec![], 0);
        let call = Value::CheckedValue(Box::new(Value::Family("Option", vec![Value::Neutral("U8".into())])));
        for v in [id, Value::SameByte(WireInputs::Transparent, vec![Value::Num(1)]), call, Value::StuckProof(Box::new(Value::Universe))] {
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
        assert_eq!(translate(&other, false).unwrap_err(), "roundTrip: wrong equality proof for result");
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
        assert!(translate(&helper, false).unwrap_err().contains("pick: inconsistent result types in Option match"));
    }

    #[test]
    fn check_discarded_arguments_in_their_scope() {
        let helper = |params: &str, call: &str| {
            let src = SOURCE.replacen("encode =", &format!("zero = \\ {params} -> U8 = 0;\nencode ="), 1)
                            .replacen("payload = 0;", &format!("payload = {call};"), 1);
            translate(&src, false)
        };
        for (params, call) in [
            ("(a : U8)", "zero unit"),
            ("(A : $ { 0 }) (a : A)", "zero U8 unit"),
            ("(a : U8) (b : Unit)", "zero unit unit"),
            ("(a : Unit)", "^ (some 3) { None => 0; Some(b) => zero b; }"),
        ] {
            let error = helper(params, call).unwrap_err();
            assert!(error.contains("encode") && error.contains("argument"), "{call}: {error}");
        }
        assert_eq!(helper("(a : Option)", "zero unit").unwrap_err(), "zero: expected a fully applied data type");
        let good = "^ (some 3) { None => 0; Some(b) => zero U8 b; }";
        assert!(helper("(A : $ { 0 }) (a : A)", good).is_ok());
    }

    #[test]
    fn both_arms_of_an_annotation_must_be_types() {
        let baseline = translate(SOURCE, false).unwrap();
        for (from, to, name) in [
            ("-> Wire =", "-> ANN =", "encode"),
            ("w : Wire", "w : ANN", "decode"),
        ] {
            let source = |other| {
                let ty = format!("(^ (sameByte 0 0) {{ True => Wire; False => {other}; }})");
                SOURCE.replacen(from, &to.replace("ANN", &ty), 1)
            };
            assert_eq!(translate(&source("U8"), false).unwrap(), baseline);
            assert_eq!(translate(&source("Wire"), false).unwrap(), baseline);
            assert!(translate(&source("Wire"), true).unwrap_err().starts_with(&format!("{name}: ")));
            let ill_typed = source("7");
            for opaque in [false, true] {
                let error = translate(&ill_typed, opaque).unwrap_err();
                assert_eq!(error, format!("{name}: inconsistent result types in Bool match at False"));
            }
        }
        let no_binder = r"False => ^ (sameByte 0 0) { True => invalid; False => (\ -> Out = invalid) 0; };";
        assert!(changed("False => invalid;", no_binder).unwrap_err().contains("lambda needs a parameter"));
        let hidden = r"unused = \ (x : U8) (y : (^ (sameByte x 0) { True => U8; False => 7; })) -> U8 = 0;
encode =";
        assert_eq!(changed("encode =", hidden).unwrap_err(), "unused: inconsistent result types in Bool match at False");
    }

    #[test]
    fn a_universe_alias_still_requires_a_type_argument() {
        let saved = |call| changed("encode =", &format!(r"Small = $ {{ 0 }};
select = \ (A : Small) (x : A) -> A = x;
saved = {call};
encode ="));
        let direct = saved("select U8 7").unwrap();
        assert_eq!(saved("select (^ (sameByte 0 0) { True => U8; False => Unit; }) 7").unwrap(), direct);
        assert_eq!(saved("select 7").unwrap_err(), "saved: expected a type argument");
        assert_eq!(saved("select Small").unwrap_err(), "saved: expected a type argument");
        assert_eq!(saved("select U8 unit").unwrap_err(), "saved: wrong argument type");
    }

    #[test]
    fn an_equality_annotation_checks_both_endpoints() {
        let signature = |ty| changed("encode =", &format!(r"same = \ (A : $ {{ 0 }}) (x : A) -> {ty} = Eq.Refl A x;
encode ="));
        assert!(signature("Eq A x x").is_ok());
        for (ty, reason) in [
            ("Eq A x", "equality needs a type and two endpoints"),
            ("Eq A x x x", "too many arguments to Eq"),
            ("Eq 7 x x", "expected a type argument"),
            ("Eq A 7 x", "wrong equality endpoint type"),
            ("Eq A x 7", "wrong equality endpoint type"),
            ("Eq A x (^ (sameByte 0 0) { True => x; False => 7; })", "inconsistent result types in Bool match at False"),
        ] {
            assert_eq!(signature(ty).unwrap_err(), format!("same: {reason}"));
        }
    }

    #[test]
    fn equality_results_require_evidence_at_the_declared_endpoints() {
        let helper = |body: &str| changed("encode =", &format!("helper = {body};\nencode ="));
        for invalid in [
            r"\ (u : Unit) -> Eq U8 0 0 = 1",
            r"\ (u : Unit) -> Eq U8 0 1 = Eq.Refl U8 0",
            r"\ (u : Unit) -> Eq U8 0 0 = Eq.Refl U8 1",
            r"\ (u : Unit) -> Eq U8 0 0 = Eq.Refl Unit unit",
            r"\ (p : Eq U8 0 0) -> Eq U8 1 1 = p",
        ] {
            assert_eq!(helper(invalid).unwrap_err(), "helper: wrong equality proof for result");
        }
        let wrong = r"\ (u : Unit) -> Eq U8 unit unit = Eq.Refl U8 unit";
        assert_eq!(helper(wrong).unwrap_err(), "helper: wrong equality endpoint type");
        assert!(helper(r"\ (p : Eq U8 0 0) -> Eq U8 0 0 = p").is_ok());
        let fake = SOURCE.replacen("encode =", r"fake = \ (u : Unit) -> Eq U8 0 0 = 1;
encode =", 1).replace("tag = 1;", "tag = fake unit;");
        assert_eq!(translate(&fake, false).unwrap_err(), "fake: wrong equality proof for result");
        let call = |arg: &str| helper(&format!(r"(\ (p : Eq U8 0 0) -> U8 = 1) {arg}"));
        assert!(call("(Eq.Refl U8 0)").is_ok());
        for invalid in ["1", "(Eq.Refl U8 1)"] {
            assert_eq!(call(invalid).unwrap_err(), "helper: wrong equality proof for argument");
        }
    }

    #[test]
    fn a_proof_uses_the_checked_argument_after_reduction() {
        let check = |yes, no| changed("encode =", &format!(r"refl = \ (b : U8) -> Eq U8 b b = Eq.Refl U8 b;
need = \ (p : Eq U8 0 0) -> Unit = unit;
saved = need (refl (^ (sameByte 0 0) {{ True => {yes}; False => {no}; }}));
encode ="));
        assert!(check("0", "1").is_ok());
        assert_eq!(check("1", "0").unwrap_err(), "saved: wrong equality proof for argument");
        assert_eq!(check("0", "unit").unwrap_err(), "saved: inconsistent result types in Bool match at False");
    }

    #[test]
    fn an_extra_match_proves_its_own_motive() {
        let check = |n| changed("encode =", &format!(r"claim = \ (x : MaybeByte) -> $ {{ 0 }} = Eq U8 1 1;
helper = \ (x : MaybeByte) -> Eq U8 {n} {n} =
    ^ x : claim {{ None => Eq.Refl U8 1; Some(b) => Eq.Refl U8 1; }};
encode ="));
        assert!(check(1).is_ok());
        assert_eq!(check(0).unwrap_err(), "helper: wrong equality proof for result");
    }

    #[test]
    fn check_the_carrier_and_endpoints_before_replaying_the_proof() {
        let original = translate(SOURCE, false).unwrap();
        for (from, selected, other, name) in [
            ("Eq Out (decode", "Out", "Unit", "Law"),
            ("(ok x);", "ok x", "invalid", "Law"),
            ("(ok none);", "ok none", "invalid", "roundTrip"),
        ] {
            let replace = |arm| {
                let choice = format!("(^ (sameByte 0 0) {{ True => {selected}; False => {arm}; }})");
                SOURCE.replacen(from, &from.replace(selected, &choice), 1)
            };
            assert_eq!(translate(&replace(other), false).unwrap(), original);
            for opaque in [false, true] {
                let error = translate(&replace("7"), opaque).unwrap_err();
                assert_eq!(error, format!("{name}: inconsistent result types in Bool match at False"));
            }
        }
    }

    #[test]
    fn check_type_results_and_refl_arguments() {
        let bad = r"bad = \ (x : U8) -> $ { 0 } = 7;
encode =";
        assert_eq!(changed("encode =", bad).unwrap_err(), "bad: wrong result type");
        for (proof, error) in [
            ("Eq.Refl U8 unit", "wrong equality endpoint type"),
            ("Eq.Refl U8 7 7", "too many arguments to Eq.Refl"),
        ] {
            let src = format!("bad = {proof};\nencode =");
            assert_eq!(changed("encode =", &src).unwrap_err(), format!("bad: {error}"));
        }
    }

    #[test]
    fn a_generic_helper_can_take_a_pattern_variable() {
        let helper = r"wrap = \ (A : $ { 0 }) (a : A) -> Option A = Option.Some A a;
encode =";
        let src = SOURCE.replacen("encode =", helper, 1).replacen("payload = b;",
            "payload = ^ (wrap U8 b) { None => 0; Some(b) => b; };", 1);
        assert!(translate(&src, false).is_ok());
        let bad = src.replace("wrap U8 b", "wrap U8 unit");
        assert_eq!(translate(&bad, false).unwrap_err(), "encode: wrong argument type");
    }

    #[test]
    fn check_calls_before_binding_their_results() {
        for (signature, call, problem) in [
            ("(a : U8) -> U8", "zero unit", "saved: wrong argument type"),
            ("(a : U8) (b : Unit) -> U8", "zero unit", "saved: wrong argument type"),
            ("(a : U8) -> Unit", "zero 3", "zero: wrong result type"),
        ] {
            let helper = format!("zero = \\ {signature} = 0;\nsaved = {call};\nencode =");
            let error = changed("encode =", &helper).unwrap_err();
            assert_eq!(error, problem, "{signature}");
        }
    }

    #[test]
    fn check_before_saving_a_reduced_binding() {
        let define = |other| changed("invalid = Result.Err MaybeByte Unit unit;", &format!(
            "invalid = Result.Err MaybeByte ((^ (some 3) {{
                Some(b) => &{{ A = Unit; n = b; }};
                None => &{{ n = 0; A = {other}; }};
            }}).A) unit;"));
        assert_eq!(define("U8").unwrap(), translate(SOURCE, false).unwrap());
        assert_eq!(define("7").unwrap_err(), "invalid: inconsistent result types in Option match at None");
        let bad = "saved = sameByte unit;\nencode =";
        assert_eq!(changed("encode =", bad).unwrap_err(), "saved: wrong sameByte argument type");
        let projected = SOURCE.replace("invalid = Result.Err MaybeByte Unit unit;",
            "invalid = Result.Err MaybeByte ((^ (sameByte 0 0) { True => &{ A = Unit; }; False => &{ A = 7; }; }).A) unit;");
        for opaque in [false, true] {
            assert_eq!(translate(&projected, opaque).unwrap_err(), "invalid: inconsistent result types in Bool match at False");
        }
        for value in [
            "^ (sameByte 0 0) { True => ok; False => 7; }",
            "(^ (sameByte 0 0) { True => &{ f = ok; }; False => &{ f = 7; }; }).f",
            "&{ unused = ^ (sameByte 0 0) { True => ok; False => 7; }; }",
        ] {
            let error = changed("encode =", &format!("saved = {value};\nencode =")).unwrap_err();
            assert_eq!(error, "saved: inconsistent result types in Bool match at False");
        }
    }

    #[test]
    fn check_helpers_even_when_no_client_calls_them() {
        let bad = r"\ (x : U8) -> U8 = ^ (sameByte 0 0) { True => x; False => unit; }";
        for body in [bad.to_string(), format!("&{{ h = {bad}; }}"), format!("(&{{ h = {bad}; }}).h")] {
            let error = changed("encode =", &format!("saved = {body};\nencode =")).unwrap_err();
            assert_eq!(error, "saved: inconsistent result types in Bool match at False");
        }
        let hidden = "alias = ^ (sameByte 0 0) { True => encode; False => 7; };\ndecode =";
        assert_eq!(changed("decode =", hidden).unwrap_err(), "alias: expected a runtime value");
    }

    #[test]
    fn check_discarded_choices_in_the_returned_expression() {
        let exports = "&{ encode = encode; decode = decode; roundTrip = roundTrip; }";
        let unit = format!("(&{{ r = {exports}; q = ^ (sameByte 0 0) {{ True => ok; False => 7; }}; }}).r");
        assert_eq!(changed(exports, &unit).unwrap_err(), "inconsistent result types in Bool match at False");
    }

    #[test]
    fn aliases_and_export_records_preserve_the_generated_unit() {
        let alias = SOURCE.replace("MaybeByte = Option U8;", "O = Option;\nMaybeByte = O U8;")
            .replace("some = Option.Some U8;", "make = Option.Some;\nsome = make U8;")
            .replace("ok = Result.Ok MaybeByte Unit;", "succeed = Result.Ok MaybeByte;\nok = succeed Unit;")
            .replace("invalid = Result.Err MaybeByte Unit unit;", "equalZero = sameByte 0;
invalid = ^ (equalZero 0) { True => Result.Err MaybeByte Unit unit; False => ok none; };");
        let exports = "&{ encode = encode; decode = decode; roundTrip = roundTrip; }";
        let grouped = SOURCE.replace(exports, &format!("exports = {exports};\nexports"));
        let reexport = SOURCE.replace(exports, &format!("helpers = {exports};
&{{ encode = helpers.encode; decode = helpers.decode; roundTrip = helpers.roundTrip; }}"));
        let expected = translate(SOURCE, false).unwrap();
        for source in [alias, grouped, reexport] {
            assert_ne!(source, SOURCE);
            assert_eq!(translate(&source, false).unwrap(), expected);
        }
    }

    #[test]
    fn calls_check_the_unselected_function() {
        let call = |head: &str| changed("False => invalid;", &format!("False => ({head}) none;"));
        let expected = changed("False => invalid;", "False => ok none;").unwrap();
        for head in [
            "^ (sameByte 0 0) { True => ok; False => Result.Ok MaybeByte Unit; }",
            "^ (Option.Some Wire w) { None => ok; Some(r) => ok; }",
            "^ (some 3) { None => ok; Some(b) => ^ (sameByte b 0) { False => ok; True => ok; }; }",
        ] {
            assert_eq!(call(head).unwrap(), expected);
        }
        for head in [
            "^ (sameByte 0 0) { True => ok; False => 7; }",
            "^ (sameByte 0 1) { True => invalid; False => ok; }",
            "^ (sameByte 0 0) { True => ok; False => Result.Err MaybeByte Unit; }",
            "^ (sameByte 0 0) { True => ok; False => Result.Ok MaybeByte U8; }",
            "^ (some 3) { None => ok; Some(b) => ^ (sameByte b 0) { False => ok; True => 7; }; }",
            "^ (Option.Some Wire w) { None => 7; Some(r) => ok; }",
        ] {
            let error = call(head).unwrap_err();
            assert!(error.starts_with("decode: inconsistent result types"), "{head}: {error}");
        }
        let opaque = SOURCE.replacen("False => invalid;",
            "False => (^ (sameByte 0 0) { True => ok; False => ok; }) none;", 1);
        assert_eq!(translate(&opaque, true).unwrap_err(), "decode: cannot choose a function from an unresolved match");

        for (unsupported, reason) in [
            (r"\ (x : MaybeByte) -> Out = ok x", "expected a runtime value"),
            ("sameByte 0", "expected a runtime value"),
            ("Result.Ok MaybeByte", "wrong arity for Result.Ok"),
        ] {
            let expr = format!("^ (sameByte 0 0) {{ True => ok; False => {unsupported}; }}");
            assert_eq!(call(&expr).unwrap_err(), format!("decode: {reason}"));
        }
    }

    #[test]
    fn check_the_record_before_calling_a_field() {
        let call = |expr: &str| changed("False => invalid;", &format!("False => {expr} none;"));
        let expected = changed("False => invalid;", "False => ok none;").unwrap();
        for expr in [
            "(^ (sameByte 0 0) { True => &{ f = ok; }; False => &{ f = ok; }; }).f",
            "(^ (sameByte 0 0) { True => &{ f = ok; g = ok; }; False => &{ g = ok; f = ok; }; }).f",
            "(&{ f = ok; previous = f none; }).f",
            "(^ (some 3) { None => &{ tag = 0; f = ok; }; Some(b) => &{ f = ok; tag = b; }; }).f",
            "(^ (some 3) { None => &{ r = &{ f = ok; }; }; Some(b) => &{ r = &{ f = ok; }; }; }).r.f",
        ] {
            assert_eq!(call(expr).unwrap(), expected);
        }
        for other in [
            "f = 7;",
            "g = ok;",
            "f = Result.Err MaybeByte Unit;",
            "f = Result.Ok MaybeByte U8;",
            "f = ok; extra = 7;",
        ] {
            let expr = format!("(^ (sameByte 0 0) {{ True => &{{ f = ok; }}; False => &{{ {other} }}; }}).f");
            assert_eq!(call(&expr).unwrap_err(), "decode: inconsistent result types in Bool match at False");
        }
        let missing = "(^ (sameByte 0 0) { True => &{ r = &{ f = ok; }; }; False => &{ r = &{ g = ok; }; }; }).r.f";
        assert_eq!(call(missing).unwrap_err(), "decode: inconsistent result types in Bool match at False");
        let nested = "(^ (some 3) {
            None => &{ f = ok; };
            Some(b) => &{ f = ^ (sameByte b 1) { True => ok; False => ok; }; };
        }).f";
        assert_eq!(call(nested).unwrap(), expected);
        let bad = nested.replace("True => ok;", "True => 7;");
        assert_eq!(call(&bad).unwrap_err(), "decode: inconsistent result types in Bool match at False");
        for (other, reason) in [
            ("unit", "inconsistent result types in Option match at Some"),
            ("Result.Ok 7 Unit", "expected a type argument"),
        ] {
            let expr = format!("(^ (some 3) {{ None => &{{ f = ok; tag = {other}; }}; Some(b) => &{{ f = ok; tag = b; }}; }}).f");
            assert_eq!(call(&expr).unwrap_err(), format!("decode: {reason}"));
        }
    }

    #[test]
    fn check_a_projected_call_at_its_own_argument() {
        let result = |expr: &str| changed("False => invalid;", &format!(
            "False => ^ (sameByte 0 0) {{ True => invalid; False => {expr}; }};"));
        for (field, reason) in [
            ("f = ok", "wrong argument type"),
            ("f = unit", "expected a constructor with its type arguments"),
            ("f = 7", "this reader needs an expected byte type for a numeral"),
            ("g = ok", "no field f"),
        ] {
            let expr = format!("(^ (some 3) {{ Some(b) => &{{ {field}; }}; None => &{{ {field}; }}; }}).f unit");
            assert_eq!(result(&expr).unwrap_err(), format!("decode: {reason}"));
        }
    }

    #[test]
    fn compare_constructor_types_but_keep_the_chosen_constructor() {
        let select = |byte| changed("False => invalid;", &format!(
            "False => ^ ((^ (sameByte 0 {byte}) {{
                True => &{{ f = Result.Err U8 U8; }};
                False => &{{ f = Result.Ok U8 U8; }};
            }}).f 7) {{ Ok(b) => ok (some b); Err(e) => invalid; }};"));
        assert_eq!(select(0).unwrap(), translate(SOURCE, false).unwrap());
        assert_eq!(select(1).unwrap(), changed("False => invalid;", "False => ok (some 7);").unwrap());
    }

    #[test]
    fn runtime_records_cannot_contain_constructor_functions_or_types() {
        let expr = "False => (^ (sameByte w.tag 0) {
            True => &{ f = Result.Err U8 U8; a = invalid; };
            False => &{ f = Result.Ok U8 U8; a = invalid; };
        }).a;";
        assert_eq!(changed("False => invalid;", expr).unwrap_err(), "decode: wrong arity for Result.Err");
        let types = expr.replace("Result.Err U8 U8", "Unit").replace("Result.Ok U8 U8", "U8");
        assert_eq!(changed("False => invalid;", &types).unwrap_err(), "decode: unknown runtime variable Unit");
    }

    #[test]
    fn check_discarded_fields_of_a_record_literal() {
        let call = |other| changed("False => invalid;", &format!(
            "False => (&{{ f = ok; other = ^ (sameByte 0 0) {{ True => 7; False => {other}; }}; }}).f none;"));
        assert!(call("8").is_ok());
        assert_eq!(call("unit").unwrap_err(), "decode: inconsistent result types in Bool match at False");
        let reversed = "False => (&{ f = ok; other = ^ (sameByte 0 0) { True => unit; False => 7; }; }).f none;";
        assert_eq!(changed("False => invalid;", reversed).unwrap_err(), "decode: inconsistent result types in Bool match at False");
        let dropped = "False => (&{ r = invalid; d = (^ (sameByte 0 0) { True => ok; False => 7; }) none; }).r;";
        assert_eq!(changed("False => invalid;", dropped).unwrap_err(), "decode: inconsistent result types in Bool match at False");
        let proof = "False => (&{ r = invalid; q = Eq.Refl U8 7; }).r;";
        assert_eq!(changed("False => invalid;", proof).unwrap_err(), "decode: unexpected proof in runtime code");
        let direct = r"False => (&{ f = \ (x : MaybeByte) -> Out = ok x; }).f none;";
        assert!(changed("False => invalid;", direct).is_ok());
    }

    #[test]
    fn check_alternatives_in_a_constructor_type_argument() {
        let call = |arm| changed("False => invalid;", &format!(
            "False => Result.Err MaybeByte (^ (sameByte 0 0) {{ True => Unit; False => {arm}; }}) unit;"));
        assert_eq!(call("U8").unwrap(), translate(SOURCE, false).unwrap());
        for bad in ["7", "unit"] {
            assert_eq!(call(bad).unwrap_err(), "decode: inconsistent result types in Bool match at False");
        }
        assert_eq!(call("Option").unwrap_err(), "decode: expected a fully applied data type");
        let nested = "^ (some 3) { None => Unit; Some(b) => b; }";
        assert_eq!(call(nested).unwrap_err(), "decode: inconsistent result types in Option match at Some");
    }

    #[test]
    fn check_the_type_before_reducing_a_projection() {
        let expected = translate(SOURCE, false).unwrap();
        for expr in [
            "Result.Err MaybeByte ARG unit",
            "^ (Option.None (Option ARG)) { None => invalid; Some(a) => invalid; }",
            "^ (Option.None (&{ x : ARG; })) { None => invalid; Some(a) => invalid; }",
            r"(\ (A : $ { 0 }) -> Out = invalid) ARG",
        ] {
            let run = |other| {
                let ty = format!("((^ (sameByte 0 0) {{ True => &{{ A = Unit; }}; False => &{{ A = {other}; }}; }}).A)");
                changed("False => invalid;", &format!("False => {};", expr.replace("ARG", &ty)))
            };
            assert_eq!(run("U8").unwrap(), expected);
            assert_eq!(run("7").unwrap_err(), "decode: inconsistent result types in Bool match at False");
        }
        let invalid = r"False => (\ (A : $ { 0 }) -> Out = invalid) 7;";
        assert_eq!(changed("False => invalid;", invalid).unwrap_err(), "decode: expected a type argument");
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
            ("^ x : Law {", "^ x : Law { None => Eq.Refl Out (ok none);", "duplicate arm"),
            ("^ x : Law {", "^ (encode x) : Law {", "needs a variable scrutinee"),
            ("sameByte w.tag 1", "sameByte w.kind 1", "no field kind"),
        ] {
            let error = changed(from, to).unwrap_err();
            assert!(error.contains(message), "{from}: {error}");
        }
    }
}
