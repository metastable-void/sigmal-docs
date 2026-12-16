// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use crate::{Checked, Compiler, Diagnostic, Result, kernel::*, parser, syntax::*};
use alloc::{collections::BTreeMap, format, string::String, vec::Vec};

type Env = BTreeMap<String, Item>;

struct Checker<'a> {
    compiler: &'a Compiler,
    kernel: Kernel,
    resolved: Env,
    path: Vec<String>,
}

pub(crate) fn check(compiler: &Compiler, source: &[u8]) -> Result<Checked> {
    let mut checker = Checker {
        compiler,
        kernel: Kernel::new(compiler.limits)?,
        resolved: Env::new(),
        path: Vec::new(),
    };
    let result = checker.unit(source, 0)?;
    Ok(Checked {
        kernel: checker.kernel,
        result,
    })
}

impl Checker<'_> {
    fn unit(&mut self, source: &[u8], depth: usize) -> Result<Item> {
        if source.len() > self.compiler.limits.source_bytes {
            return Err(Diagnostic::limit("source byte limit exceeded"));
        }
        let source = core::str::from_utf8(source).map_err(|e| {
            let i = e.valid_up_to();
            Diagnostic::new(
                i..e.error_len().map_or(source.len(), |n| i + n),
                "invalid UTF-8",
            )
        })?;
        let body = parser::parse(source)?;
        self.term(&body, &mut Env::new(), None, depth)
    }

    fn root(&mut self, key: &str, depth: usize) -> Result<Item> {
        if let Some(&v) = self.resolved.get(key) {
            return Ok(v);
        }
        if self.path.iter().any(|k| k == key) {
            return Err(Diagnostic::new(
                0..0,
                format!("dependency cycle: {} -> {}", self.path.join(" -> "), key),
            ));
        }
        if self.path.len() >= 16 {
            return Err(Diagnostic::limit("unit nesting limit exceeded"));
        }
        let value = match key {
            "machine" => self.machine()?,
            "std" => {
                let mut fields = alloc::vec![
                    (
                        "Nat".into(),
                        Item {
                            value: NAT,
                            ty: TYPE
                        }
                    ),
                    (
                        "Unit".into(),
                        Item {
                            value: UNIT_TYPE,
                            ty: TYPE
                        }
                    ),
                    (
                        "unit".into(),
                        Item {
                            value: UNIT,
                            ty: UNIT_TYPE
                        }
                    ),
                    (
                        "Bool".into(),
                        Item {
                            value: BOOL,
                            ty: TYPE
                        }
                    ),
                ];
                let prelude = self.record(fields.clone())?;
                fields.push(("prelude".into(), prelude));
                let core = self.record(fields)?;
                self.record(alloc::vec![("core".into(), core)])?
            }
            _ => {
                let source = self.compiler.units.get(key).ok_or_else(|| Diagnostic {
                    kind: crate::ErrorKind::InputMissing,
                    ..Diagnostic::new(0..0, format!("missing compile unit {key:?}"))
                })?;
                self.path.push(key.into());
                let result = self.unit(source, depth);
                self.path.pop();
                result.map_err(|mut e| {
                    if e.unit.is_none() {
                        e.unit = Some(key.into());
                    }
                    e
                })?
            }
        };
        self.resolved.insert(key.into(), value);
        Ok(value)
    }

    fn binary_type(&mut self, result: Id) -> Result<Id> {
        let var = self.kernel.put(Node::Var)?;
        let unary = self.kernel.put(Node::Pi {
            var,
            domain: U32,
            result,
        })?;
        let var = self.kernel.put(Node::Var)?;
        self.kernel.put(Node::Pi {
            var,
            domain: U32,
            result: unary,
        })
    }

    fn machine(&mut self) -> Result<Item> {
        let arithmetic = self.binary_type(U32)?;
        let comparison = self.binary_type(BOOL)?;
        let mut fields = alloc::vec![(
            "U32".into(),
            Item {
                value: U32,
                ty: TYPE
            }
        )];
        for (name, op) in [
            ("wrapAdd", Op::Add),
            ("wrapSub", Op::Sub),
            ("wrapMul", Op::Mul),
            ("bitAnd", Op::And),
            ("bitOr", Op::Or),
            ("bitXor", Op::Xor),
            ("eqWord", Op::Eq),
            ("ltWord", Op::Lt),
        ] {
            let value = self.kernel.put(Node::Builtin(op))?;
            let ty = if op.result() == BOOL {
                comparison
            } else {
                arithmetic
            };
            fields.push((name.into(), Item { value, ty }));
        }
        self.record(fields)
    }

    fn record(&mut self, fields: Vec<(String, Item)>) -> Result<Item> {
        let mut row = Vec::new();
        let mut values = Vec::new();
        for (name, item) in fields {
            row.push(Field {
                name: name.clone(),
                var: self.kernel.put(Node::Var)?,
                ty: item.ty,
            });
            values.push((name, item.value));
        }
        Ok(Item {
            value: self.kernel.put(Node::Record(values))?,
            ty: self.kernel.put(Node::Row(row))?,
        })
    }

    fn type_of(&mut self, expr: &Expr, env: &mut Env, depth: usize) -> Result<(Id, Id)> {
        if matches!(&expr.kind,Form::Record(fs) if fs.is_empty()) {
            return Ok((self.kernel.put(Node::Row(Vec::new()))?, ZERO));
        }
        let t = self.term(expr, env, None, depth)?;
        match *self.kernel.get(t.ty) {
            Node::Sort(n) => Ok((t.value, n)),
            _ => Err(Diagnostic::new(expr.span.clone(), "expected a type")),
        }
    }

    fn term(
        &mut self,
        e: &Expr,
        env: &mut Env,
        expected: Option<Id>,
        depth: usize,
    ) -> Result<Item> {
        // A root lookup continues the current traversal, even across units.
        if depth >= 32 {
            return Err(Diagnostic::limit("source checking depth limit exceeded"));
        }
        self.kernel.step(depth)?;
        let item = self.infer(e, env, expected, depth + 1).map_err(|mut err| {
            if err.unit.is_none() && err.span == (0..0) {
                err.span = e.span.clone();
            }
            err
        })?;
        if let Some(ty) = expected {
            if !self.kernel.equal(item.ty, ty, 0)? {
                return Err(Diagnostic::new(
                    e.span.clone(),
                    "expression does not have the expected type",
                ));
            }
            return Ok(Item { ty, ..item });
        }
        Ok(item)
    }

    fn infer(&mut self, e: &Expr, env: &mut Env, expected: Option<Id>, d: usize) -> Result<Item> {
        match &e.kind {
            Form::Var(name) => env
                .get(name)
                .copied()
                .ok_or_else(|| Diagnostic::new(e.span.clone(), format!("unbound name {name:?}"))),
            Form::Root(key) => self.root(key, d),
            Form::Number(text) => {
                let ty = expected.unwrap_or(NAT);
                if !matches!(ty, U32 | NAT) {
                    return Err(Diagnostic::new(
                        e.span.clone(),
                        "expected type cannot take an integer literal",
                    ));
                }
                let n = integer(text, expected.is_some())?;
                let value = if ty == NAT {
                    self.kernel.put(Node::Natural(n))?
                } else {
                    let word = u32::try_from(n)
                        .map_err(|_| Diagnostic::new(e.span.clone(), "literal exceeds U32"))?;
                    self.kernel.put(Node::Word(word))?
                };
                Ok(Item { value, ty })
            }
            Form::Sort(level) => {
                let n = self.term(level, env, Some(NAT), d)?.value;
                let next = self.kernel.next(n)?;
                Ok(Item {
                    value: self.kernel.put(Node::Sort(n))?,
                    ty: self.kernel.put(Node::Sort(next))?,
                })
            }
            Form::Lambda(name, dom, result, body) => {
                let (domain, _) = self.type_of(dom, env, d)?;
                let mut scope = env.clone();
                let var = self.kernel.put(Node::Var)?;
                if let Some(k) = name {
                    scope.insert(
                        k.clone(),
                        Item {
                            value: var,
                            ty: domain,
                        },
                    );
                }
                let (result, _) = self.type_of(result, &mut scope, d)?;
                let body = self.term(body, &mut scope, Some(result), d)?.value;
                Ok(Item {
                    value: self.kernel.put(Node::Lam { var, body })?,
                    ty: self.kernel.put(Node::Pi {
                        var,
                        domain,
                        result,
                    })?,
                })
            }
            Form::Pi(name, dom, result) => {
                let (domain, a) = self.type_of(dom, env, d)?;
                let mut scope = env.clone();
                let var = self.kernel.put(Node::Var)?;
                if let Some(k) = name {
                    scope.insert(
                        k.clone(),
                        Item {
                            value: var,
                            ty: domain,
                        },
                    );
                }
                let (result, b) = self.type_of(result, &mut scope, d)?;
                let bound = self.kernel.bound(var, b)?;
                let level = self.kernel.max(a, bound)?;
                Ok(Item {
                    value: self.kernel.put(Node::Pi {
                        var,
                        domain,
                        result,
                    })?,
                    ty: self.kernel.put(Node::Sort(level))?,
                })
            }
            Form::Apply(operator, operand) => self.application(operator, operand, env, d, false),
            Form::Project(base, key) => {
                let obj = self.term(base, env, None, d)?;
                self.field(obj, key)
            }
            Form::Block(bindings, result) => {
                let mut scope = env.clone();
                let mut defined = alloc::collections::BTreeSet::new();
                for binding in bindings {
                    match binding {
                        Binding::Define(name, ann, expr) => {
                            let ty = ann
                                .as_ref()
                                .map(|a| self.type_of(a, &mut scope, d).map(|(t, _)| t))
                                .transpose()?;
                            let item = self.term(expr, &mut scope, ty, d)?;
                            if let Some(key) = name {
                                define(&mut scope, &mut defined, key, item, expr)?;
                            }
                        }
                        Binding::Open(keys, expr) => {
                            let obj = self.term(expr, &mut scope, None, d)?;
                            let Node::Row(row) = self.kernel.get(obj.ty) else {
                                return Err(Diagnostic::new(
                                    expr.span.clone(),
                                    "expected a record to open",
                                ));
                            };
                            let keys = keys.clone().unwrap_or_else(|| {
                                row.iter()
                                    .map(|f| (f.name.clone(), Some(f.name.clone())))
                                    .collect()
                            });
                            let mut seen = alloc::collections::BTreeSet::new();
                            for (key, name) in keys {
                                if !seen.insert(key.clone()) {
                                    return Err(Diagnostic::new(
                                        expr.span.clone(),
                                        "duplicate field selector",
                                    ));
                                }
                                let field = self.field(obj, &key)?;
                                if let Some(k) = name {
                                    define(&mut scope, &mut defined, &k, field, expr)?;
                                }
                            }
                        }
                    }
                }
                match result {
                    Some(last) => self.term(last, &mut scope, expected, d),
                    None => Ok(Item {
                        value: UNIT,
                        ty: UNIT_TYPE,
                    }),
                }
            }
            Form::Enum(keys) => {
                let mut keys = keys.clone();
                keys.sort_unstable();
                if keys.windows(2).any(|p| p[0] == p[1]) {
                    return Err(Diagnostic::new(e.span.clone(), "duplicate constructor key"));
                }
                Ok(Item {
                    value: self.kernel.put(Node::Family(None, keys))?,
                    ty: TYPE,
                })
            }
            Form::Match(subject, arms) => self.cases(subject, arms, env, expected, d),
            Form::Row(fields) => {
                let mut scope = env.clone();
                let mut row = Vec::new();
                let mut levels = Vec::new();
                for (name, a) in fields {
                    if levels.len() >= 256 {
                        return Err(Diagnostic::limit("record field limit exceeded"));
                    }
                    if scope_contains(&row, name) {
                        return Err(Diagnostic::new(a.span.clone(), "duplicate record key"));
                    }
                    let (ty, level) = self.type_of(a, &mut scope, d)?;
                    let var = self.kernel.put(Node::Var)?;
                    scope.insert(name.clone(), Item { value: var, ty });
                    row.push(Field {
                        name: name.clone(),
                        var,
                        ty,
                    });
                    levels.push((var, level));
                }
                let mut level = ZERO;
                for (var, l) in levels.into_iter().rev() {
                    let bound = self.kernel.bound(var, level)?;
                    level = self.kernel.max(l, bound)?;
                }
                Ok(Item {
                    value: self.kernel.put(Node::Row(row))?,
                    ty: self.kernel.put(Node::Sort(level))?,
                })
            }
            Form::Record(fields) => {
                if fields.is_empty()
                    && expected.is_some_and(|t| matches!(self.kernel.get(t), Node::Sort(_)))
                {
                    return Ok(Item {
                        value: self.kernel.put(Node::Row(Vec::new()))?,
                        ty: TYPE,
                    });
                }
                self.literal(fields, env, expected, d)
            }
        }
    }

    fn cases(
        &mut self,
        subject: &Expr,
        arms: &[(String, Expr)],
        env: &mut Env,
        expected: Option<Id>,
        depth: usize,
    ) -> Result<Item> {
        let input = self.term(subject, env, None, depth)?;
        let Node::Family(_, keys) = self.kernel.get(input.ty) else {
            return Err(Diagnostic::unsupported(
                "matching requires a family of nullary constructors",
            ));
        };
        let mut ordered = alloc::vec![None; keys.len()];
        for (key, branch) in arms {
            let index = keys.binary_search(key).map_err(|_| {
                Diagnostic::new(branch.span.clone(), format!("unknown constructor {key:?}"))
            })?;
            if ordered[index].replace(branch).is_some() {
                return Err(Diagnostic::new(branch.span.clone(), "duplicate match arm"));
            }
        }
        if let Some(i) = ordered.iter().position(Option::is_none) {
            return Err(Diagnostic::new(
                subject.span.clone(),
                format!("missing match arm for {:?}", keys[i]),
            ));
        }
        // Without an expected result, synthesize each arm independently. No arm
        // supplies a default for the others. Check every arm before reducing.
        let mut result = expected;
        let mut values = Vec::with_capacity(ordered.len());
        for branch in ordered.into_iter().flatten() {
            let item = self.term(branch, env, expected, depth)?;
            if let Some(ty) = result {
                if expected.is_none() && !self.kernel.equal(item.ty, ty, 0)? {
                    return Err(Diagnostic::new(
                        branch.span.clone(),
                        "match arms have different types",
                    ));
                }
            } else {
                result = Some(item.ty);
            }
            values.push(item.value);
        }
        let ty = result.ok_or_else(|| {
            Diagnostic::new(
                subject.span.clone(),
                "an empty match requires an expected type",
            )
        })?;
        Ok(Item {
            value: self.kernel.cases(input.ty, input.value, ty, values)?,
            ty,
        })
    }

    fn field(&mut self, obj: Item, key: &str) -> Result<Item> {
        if let Node::Family(_, keys) = self.kernel.get(obj.value) {
            let index = keys
                .binary_search_by(|k| k.as_str().cmp(key))
                .map_err(|_| Diagnostic::new(0..0, format!("unknown constructor {key:?}")))?;
            return Ok(Item {
                ty: obj.value,
                value: self.kernel.put(Node::Constructor(obj.value, index))?,
            });
        }
        let Node::Row(row) = self.kernel.get(obj.ty).clone() else {
            return Err(Diagnostic::new(0..0, "projection requires a record"));
        };
        let ty = self.kernel.field_type(&row, obj.value, key, 0)?;
        Ok(Item {
            ty,
            value: self.kernel.project(obj.value, key)?,
        })
    }

    fn application(
        &mut self,
        operator: &Expr,
        operand: &Expr,
        env: &mut Env,
        d: usize,
        preview: bool,
    ) -> Result<Item> {
        let f = if preview {
            self.hint(operator, env, None, d)?
        } else {
            self.term(operator, env, None, d)?
        };
        let Node::Pi {
            var,
            domain,
            result,
        } = *self.kernel.get(f.ty)
        else {
            return Err(Diagnostic::new(
                operator.span.clone(),
                "expected a function",
            ));
        };
        // A constant function can tell us a later field's value while its
        // argument waits for a type. The normal pass still checks the argument.
        if preview && let Node::Lam { var: binder, body } = *self.kernel.get(f.value) {
            let fresh = self.kernel.put(Node::Var)?;
            let ty = self.kernel.replace(result, var, fresh, 0)?;
            let value = self.kernel.replace(body, binder, fresh, 0)?;
            if self.kernel.equal(ty, result, 0)? && self.kernel.equal(value, body, 0)? {
                return Ok(Item { value, ty });
            }
        }
        let x = self.term(operand, env, Some(domain), d)?.value;
        Ok(Item {
            value: self.kernel.apply(f.value, x, 0)?,
            ty: self.kernel.replace(result, var, x, 0)?,
        })
    }

    fn hint(
        &mut self,
        e: &Expr,
        env: &mut Env,
        expected: Option<Id>,
        depth: usize,
    ) -> Result<Item> {
        let Form::Apply(operator, operand) = &e.kind else {
            return self.term(e, env, expected, depth);
        };
        self.kernel.step(depth)?;
        self.application(operator, operand, env, depth + 1, true)
    }

    fn literal(
        &mut self,
        fields: &[(String, Expr)],
        env: &Env,
        expected: Option<Id>,
        d: usize,
    ) -> Result<Item> {
        if fields.len() > 256 {
            return Err(Diagnostic::limit("record field limit exceeded"));
        }
        let mut scope = env.clone();
        let Some(ty) = expected else {
            let mut values = Vec::with_capacity(fields.len());
            for (name, expr) in fields {
                let item = self.term(expr, &mut scope, None, d)?;
                scope.insert(name.clone(), item);
                values.push((name.clone(), item));
            }
            return self.record(values);
        };
        let Node::Row(row) = self.kernel.get(ty) else {
            return Err(Diagnostic::new(0..0, "expected a record type"));
        };
        if row.len() != fields.len() {
            return Err(Diagnostic::new(0..0, "record has the wrong field set"));
        }
        let mut by_key: BTreeMap<_, _> = row.iter().map(|f| (&f.name, f)).collect();
        let mut ordered = Vec::with_capacity(fields.len());
        for (key, expr) in fields {
            let field = by_key.remove(key).ok_or_else(|| {
                Diagnostic::new(
                    expr.span.clone(),
                    format!("unexpected or repeated field {key:?}"),
                )
            })?;
            ordered.push(field.clone());
        }
        let reordered = row.iter().zip(&ordered).any(|(a, b)| a.var != b.var);
        let mut known = BTreeMap::new();
        let mut checked = BTreeMap::new();
        let mut unavailable = BTreeMap::new();
        if reordered {
            // Test whether a field type still mentions an unavailable slot by
            // renaming just those slots. The renamed type stays local to this test.
            for field in &ordered {
                unavailable.insert(field.var, self.kernel.put(Node::Var)?);
            }
            let mut hints = BTreeMap::new();
            let mut blocked = false;
            let mut partial = env.clone();
            for (field, (name, expr)) in ordered.iter().zip(fields) {
                let expected = self.kernel.rewrite(field.ty, &known, 0)?;
                let renamed = self.kernel.rewrite(expected, &unavailable, 0)?;
                if self.kernel.equal(renamed, expected, 0)? {
                    if blocked && matches!(expr.kind, Form::Apply(..)) {
                        // A call can reveal a constant result before its
                        // argument is available. Check the actual call below.
                        match self.hint(expr, &mut partial, Some(expected), d) {
                            Ok(item) if self.kernel.equal(item.ty, expected, 0)? => {
                                hints.insert(field.var, item.value);
                            }
                            Err(e) if e.kind == crate::ErrorKind::Limit => return Err(e),
                            _ => {}
                        }
                    } else {
                        match self.term(expr, &mut partial, Some(expected), d) {
                            Ok(item) => {
                                unavailable.remove(&field.var);
                                known.insert(field.var, item.value);
                                partial.insert(name.clone(), item);
                                checked.insert(field.var, item);
                                continue;
                            }
                            Err(e)
                                if !blocked
                                    || e.kind == crate::ErrorKind::Limit
                                    || matches!(&expr.kind, Form::Var(key) if partial.contains_key(key)) =>
                            {
                                return Err(e);
                            }
                            _ => {}
                        }
                    }
                }
                blocked = true;
                // A deferred field shadows any outer binding of the same name.
                partial.remove(name);
            }
            for (slot, value) in hints {
                unavailable.remove(&slot);
                known.insert(slot, value);
            }
        }
        let mut values = Vec::with_capacity(fields.len());
        for (field, (name, expr)) in ordered.iter().zip(fields) {
            let item = if let Some(&item) = checked.get(&field.var) {
                item
            } else {
                let expected = self.kernel.rewrite(field.ty, &known, 0)?;
                if !unavailable.is_empty() {
                    let renamed = self.kernel.rewrite(expected, &unavailable, 0)?;
                    if !self.kernel.equal(renamed, expected, 0)? {
                        return Err(Diagnostic::unsupported(format!(
                            "cannot determine the type of {name:?} from later initializers"
                        )));
                    }
                    unavailable.remove(&field.var);
                }
                let item = self.term(expr, &mut scope, Some(expected), d)?;
                if let Some(guess) = known.insert(field.var, item.value)
                    && !self.kernel.equal(guess, item.value, 0)?
                {
                    return Err(Diagnostic::new(
                        expr.span.clone(),
                        "inconsistent record initializer",
                    ));
                }
                item
            };
            scope.insert(name.clone(), item);
            values.push((name.clone(), item.value));
        }
        Ok(Item {
            value: self.kernel.put(Node::Record(values))?,
            ty,
        })
    }
}

fn scope_contains(row: &[Field], name: &str) -> bool {
    row.iter().any(|field| field.name == name)
}

fn define(
    env: &mut Env,
    defined: &mut alloc::collections::BTreeSet<String>,
    key: &str,
    item: Item,
    at: &Expr,
) -> Result<()> {
    if !defined.insert(key.into()) {
        return Err(Diagnostic::new(
            at.span.clone(),
            format!("duplicate definition {key:?}"),
        ));
    }
    env.insert(key.into(), item);
    Ok(())
}

fn integer(text: &str, expected: bool) -> Result<u128> {
    let text = text.replace('_', "");
    let (base, digits) = match text.get(..2) {
        Some("0x") => (16, &text[2..]),
        Some("0o") => (8, &text[2..]),
        Some("0b") => (2, &text[2..]),
        _ => (10, text.as_str()),
    };
    let limit = || Diagnostic::limit("integer exceeds this compiler's 128-bit literal limit");
    if base != 10 || !digits.contains(['.', 'e', 'E']) {
        return u128::from_str_radix(digits, base).map_err(|_| limit());
    }
    if !expected {
        return Err(Diagnostic::unsupported(
            "an unconstrained decimal needs Rat, outside this compiler profile",
        ));
    }
    let (mantissa, exp) = digits.split_once(['e', 'E']).unwrap_or((digits, "0"));
    let scale = mantissa.split_once('.').map_or(0, |(_, s)| s.len() as i64);
    let coefficient = mantissa.replace('.', "");
    if coefficient.bytes().all(|b| b == b'0') {
        return Ok(0);
    }
    let trimmed = coefficient.trim_end_matches('0');
    let shift = exp
        .parse::<i64>()
        .map_err(|_| limit())?
        .checked_sub(scale)
        .and_then(|n| n.checked_add((coefficient.len() - trimmed.len()) as i64))
        .ok_or_else(limit)?;
    if shift < 0 {
        return Err(Diagnostic::new(0..0, "fractional value at an integer type"));
    }
    let mul = 10u128
        .checked_pow(shift.try_into().map_err(|_| limit())?)
        .ok_or_else(limit)?;
    trimmed
        .parse::<u128>()
        .map_err(|_| limit())?
        .checked_mul(mul)
        .ok_or_else(limit)
}
