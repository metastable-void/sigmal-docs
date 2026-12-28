// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::Checker;
use crate::{
    Diagnostic, Result,
    kernel::{Nat, Symbol},
    syntax::{
        Arm, Binding, Expr, Form, Identity, Key, PatternBinder, PriorName, Site, SitePart, Target,
    },
};
use alloc::{rc::Rc, vec::Vec};

use SitePart::{BindingKey, ComputedKey, Index, Key as Named, Role};

// shortcut: store at most 32,768 path parts per source unit; share path prefixes if larger units need them.
const MAX_SITE_PARTS: usize = 32_768;

pub(crate) fn assign(expr: &Expr) -> Result<()> {
    let mut paths = Paths::default();
    walk(expr, &mut paths);
    match paths.overflow {
        Some(offset) => {
            Err(Diagnostic::limit("source site path budget exceeded").at(&(offset..offset)))
        }
        None => Ok(()),
    }
}

#[derive(Default)]
struct Paths {
    parts: Vec<SitePart>,
    stored: usize,
    introduced: usize,
    overflow: Option<usize>,
}

#[derive(Default)]
struct Chain {
    previous: Option<Rc<PriorName>>,
    anonymous: usize,
    computed: usize,
}

fn within(path: &mut Paths, parts: impl IntoIterator<Item = SitePart>, f: impl FnOnce(&mut Paths)) {
    let len = path.parts.len();
    path.parts.extend(parts);
    f(path);
    path.parts.truncate(len);
}

fn introduce(site: &Site, path: &mut Paths) {
    path.introduced += 1;
    if path.overflow.is_some() || site.path.get().is_some() {
        return;
    }
    if path.parts.len() > MAX_SITE_PARTS - path.stored {
        path.overflow = Some(site.offset);
        return;
    }
    path.stored += path.parts.len();
    let _ = site.path.set(path.parts.clone());
}

fn identity(identity: &Identity, path: &mut Paths) {
    match identity {
        Identity::Local(site) => introduce(site, path),
        Identity::Computed(expr) => walk(expr, path),
        Identity::Text(_) => (),
    }
}

fn key_expression(key: &Key, path: &mut Paths, index: usize) {
    within(path, [Role(b'k'), Index(index)], |path| {
        identity(&key.name, path)
    });
}

fn binding(binding: &Binding, path: &mut Paths, chain: &mut Chain) {
    let index = chain.anonymous;
    let before = path.introduced;
    match binding {
        Binding::Define(name, annotation, value) => {
            if let Some(name) = name {
                let before = path.introduced;
                key_expression(name, path, chain.computed);
                chain.computed += usize::from(path.introduced != before);
            }
            let owner = name.as_ref().map_or(Index(index), |name| {
                BindingKey(name.resolved.clone(), chain.previous.clone())
            });
            within(path, [Role(b'd'), owner], |path| {
                if let Some(annotation) = annotation {
                    within(path, [Role(b't')], |path| walk(annotation, path));
                }
                within(path, [Role(b'v')], |path| walk(value, path));
            });
        }
        Binding::Register(_, ty, value) => within(path, [Role(b'g'), Index(index)], |path| {
            within(path, [Role(b't')], |path| walk(ty, path));
            within(path, [Role(b'v')], |path| walk(value, path));
        }),
        Binding::Open(keys, value) => within(path, [Role(b'o'), Index(index)], |path| {
            within(path, [Role(b'v')], |path| walk(value, path));
            if let Some(keys) = keys {
                let mut site_bearing = 0;
                for (key, target, annotation) in keys {
                    let before = path.introduced;
                    key_expression(key, path, site_bearing);
                    if let Target::Named(key) = target {
                        within(path, [Role(b'n')], |path| {
                            key_expression(key, path, site_bearing)
                        });
                    }
                    if let Some(annotation) = annotation {
                        within(path, [Role(b't'), Index(site_bearing)], |path| {
                            walk(annotation, path)
                        });
                    }
                    site_bearing += usize::from(path.introduced != before);
                }
            }
        }),
        Binding::Destructure(key, binders, value) => {
            within(path, [Role(b'x'), Index(index)], |path| {
                key_expression(key, path, 0);
                for (i, binder) in binders.iter().enumerate() {
                    within(path, [Role(b'p')], |path| pattern_binder(binder, path, i));
                }
                within(path, [Role(b'v')], |path| walk(value, path));
            })
        }
    }
    if let Binding::Define(Some(name), ..) = binding {
        chain.previous = Some(Rc::new(PriorName {
            key: name.resolved.clone(),
            previous: chain.previous.take(),
        }));
    }
    // DECISION(2026-12-28): Count only site-bearing anonymous bindings. Why: an unrelated site-free binding must not move a later local symbol. Rejected: counting every anonymous binding (discarding a value changed a later lookup path).
    if !matches!(binding, Binding::Define(Some(_), ..)) && path.introduced != before {
        chain.anonymous += 1;
    }
}

fn pattern_binder(binder: &PatternBinder, path: &mut Paths, index: usize) {
    if let Some(name) = &binder.name {
        key_expression(name, path, index);
    }
    if let Some(annotation) = &binder.annotation {
        within(path, [Role(b't'), Index(index)], |path| {
            walk(annotation, path)
        });
    }
}

fn arm(arm: &Arm, path: &mut Paths, index: usize) -> bool {
    let before = path.introduced;
    key_expression(&arm.key, path, index);
    let key_has_site = path.introduced != before;
    within(
        path,
        [Role(b'a'), Named(arm.key.resolved.clone())],
        |path| {
            for (i, binder) in arm.binders.iter().enumerate() {
                pattern_binder(binder, path, i);
            }
            within(path, [Role(b'v')], |path| walk(&arm.body, path));
        },
    );
    key_has_site
}

fn fields(fields: &[(Key, Expr)], path: &mut Paths) {
    let mut computed = 0;
    let mut site_labels = 0;
    for (key, value) in fields {
        let owner = if matches!(key.name, Identity::Text(_)) {
            Named(key.resolved.clone())
        } else {
            ComputedKey(key.resolved.clone(), computed)
        };
        if !matches!(key.name, Identity::Text(_)) {
            let before = path.introduced;
            key_expression(key, path, site_labels);
            site_labels += usize::from(path.introduced != before);
            computed += 1;
        }
        within(path, [Role(b'f'), owner], |path| walk(value, path));
    }
}

fn ascribed(value: &Expr, annotation: &Expr, path: &mut Paths, depth: usize, chain: Chain) {
    if let Form::Ascribe(inner, inner_annotation) = &value.kind {
        ascribed(inner, inner_annotation, path, depth + 1, chain);
    } else {
        result(value, path, chain, depth + 1);
    }
    within(path, [Role(b't'), Index(depth)], |path| {
        walk(annotation, path)
    });
}

fn result(expr: &Expr, path: &mut Paths, chain: Chain, annotation_depth: usize) {
    match &expr.kind {
        Form::Block(bindings, tail) => {
            block(bindings, tail.as_deref(), path, chain, annotation_depth)
        }
        Form::Ascribe(value, annotation) => {
            ascribed(value, annotation, path, annotation_depth, chain)
        }
        Form::Apply(..) => application(expr, path, chain, annotation_depth),
        _ => walk(expr, path),
    }
}

fn block(
    bindings: &[Binding],
    tail: Option<&Expr>,
    path: &mut Paths,
    mut chain: Chain,
    annotation_depth: usize,
) {
    for binding in bindings {
        self::binding(binding, path, &mut chain);
    }
    if let Some(tail) = tail {
        result(tail, path, chain, annotation_depth);
    }
}

// DECISION(2026-12-25): Flatten application heads through result blocks and ascriptions. Why: these wrappers leave argument introductions in place. Rejected: ending the spine at a wrapper (equivalent calls gave different site paths).
fn application(expr: &Expr, path: &mut Paths, mut chain: Chain, mut depth: usize) {
    let mut args = Vec::new();
    let mut annotations = Vec::new();
    let mut head = Some(expr);
    while let Some(current) = head {
        match &current.kind {
            Form::Apply(function, arg) => {
                args.push(arg.as_ref());
                head = Some(function);
            }
            Form::Block(bindings, tail) => {
                for binding in bindings {
                    self::binding(binding, path, &mut chain);
                }
                head = tail.as_deref();
            }
            Form::Ascribe(value, annotation) => {
                annotations.push((args.len(), depth, annotation.as_ref()));
                depth += 1;
                head = Some(value);
            }
            _ => break,
        }
    }
    let count = args.len();
    if let Some(head) = head {
        within(path, [Role(b'A'), Role(b'h')], |path| walk(head, path));
    }
    for (outside, depth, annotation) in annotations.into_iter().rev() {
        within(
            path,
            [
                Role(b'A'),
                Role(b'h'),
                Role(b't'),
                Index(count - outside),
                Index(depth),
            ],
            |path| walk(annotation, path),
        );
    }
    for (i, arg) in args.into_iter().rev().enumerate() {
        within(path, [Role(b'A'), Role(b'a'), Index(i)], |path| {
            walk(arg, path)
        });
    }
}

fn walk(expr: &Expr, path: &mut Paths) {
    match &expr.kind {
        Form::Local(site) => introduce(site, path),
        Form::Var(key) => within(path, [Role(b'V')], |path| key_expression(key, path, 0)),
        Form::Root(key) => within(path, [Role(b'O')], |path| key_expression(key, path, 0)),
        Form::Sort(level) => within(path, [Role(b's')], |path| walk(level, path)),
        Form::Apply(..) => application(expr, path, Chain::default(), 0),
        Form::Ascribe(value, annotation) => ascribed(value, annotation, path, 0, Chain::default()),
        Form::Project(base, key) => {
            within(path, [Role(b'P'), Role(b'b')], |path| walk(base, path));
            within(path, [Role(b'P')], |path| key_expression(key, path, 0));
        }
        // DECISION(2026-12-24): Give each grouped parameter the path of its nested lambda. Why: regrouping parameters must preserve brands. Rejected: one slot per group (grouped and nested forms got different brands).
        Form::Lambda(parameters, result, body) => {
            let base = path.parts.len();
            for (name, domain) in parameters {
                path.parts.push(Role(b'L'));
                if let Some(name) = name {
                    key_expression(name, path, 0);
                }
                within(path, [Role(b'p'), Index(0)], |path| walk(domain, path));
                path.parts.push(Role(b'b'));
            }
            if parameters.is_empty() {
                path.parts.push(Role(b'L'));
            } else {
                path.parts.pop();
            }
            within(path, [Role(b'r')], |path| walk(result, path));
            within(path, [Role(b'b')], |path| walk(body, path));
            path.parts.truncate(base);
        }
        Form::Decrease(key, proof, body) => within(path, [Role(b'D')], |path| {
            key_expression(key, path, 0);
            within(path, [Role(b'p')], |path| walk(proof, path));
            within(path, [Role(b'b')], |path| walk(body, path));
        }),
        Form::Pi(name, domain, body) => within(path, [Role(b'I')], |path| {
            if let Some(name) = name {
                key_expression(name, path, 0);
            }
            within(path, [Role(b'd')], |path| walk(domain, path));
            within(path, [Role(b'b')], |path| walk(body, path));
        }),
        // DECISION(2026-12-25): Keep one owner chain across result-position blocks. Why: lexical wrappers leave the introductions of earlier and later bindings in order. Rejected: dropping block markers without numbering shadowed binders (different sites would collide).
        Form::Block(bindings, result) => {
            block(bindings, result.as_deref(), path, Chain::default(), 0)
        }
        Form::Record(fields) => within(path, [Role(b'R')], |path| self::fields(fields, path)),
        Form::Row(identity, fields) => within(path, [Role(b'W')], |path| {
            if let Some(identity) = identity {
                within(path, [Role(b'i')], |path| self::identity(identity, path));
            }
            self::fields(fields, path);
        }),
        Form::Enum(identity, fields) => within(path, [Role(b'E')], |path| {
            if let Some(identity) = identity {
                within(path, [Role(b'i')], |path| self::identity(identity, path));
            }
            self::fields(fields, path);
        }),
        Form::Match(subject, motive, arms) => within(path, [Role(b'M')], |path| {
            within(path, [Role(b's')], |path| walk(subject, path));
            if let Some(motive) = motive {
                within(path, [Role(b'm')], |path| walk(motive, path));
            }
            let mut site_bearing = 0;
            for arm in arms {
                site_bearing += usize::from(self::arm(arm, path, site_bearing));
            }
        }),
        Form::Literal(_) | Form::Hole | Form::Number(_) | Form::ImplicitResult => (),
    }
}

fn bytes(out: &mut Vec<u8>, payload: &[u8]) {
    out.extend_from_slice(&(payload.len() as u64).to_be_bytes());
    out.extend_from_slice(payload);
}

impl Checker<'_> {
    pub(super) fn site_path(&self, site: &Site) -> Result<Vec<u8>> {
        let parts = site.path.get().ok_or_else(|| {
            Diagnostic::unsupported("local symbol has no owner path")
                .at(&(site.offset..site.offset))
        })?;
        let mut out = b"sigmal-local-site-v10".to_vec();
        for part in parts {
            match part {
                Role(role) => out.extend_from_slice(&[0, *role]),
                Index(index) => {
                    out.push(1);
                    out.extend_from_slice(&(*index as u64).to_be_bytes());
                }
                Named(key) => {
                    out.push(2);
                    let symbol = key
                        .get()
                        .ok_or_else(|| Diagnostic::unsupported("owner key was not resolved"))?;
                    self.encode_symbol(symbol, &site.origin, &mut out)?;
                }
                BindingKey(key, previous) => {
                    out.push(3);
                    let symbol = key
                        .get()
                        .ok_or_else(|| Diagnostic::unsupported("owner key was not resolved"))?;
                    self.encode_symbol(symbol, &site.origin, &mut out)?;
                    let mut rank = 0u64;
                    let mut previous = previous.as_deref();
                    while let Some(node) = previous {
                        let earlier = node.key.get().ok_or_else(|| {
                            Diagnostic::unsupported("earlier owner key was not resolved")
                        })?;
                        rank += u64::from(earlier == symbol);
                        previous = node.previous.as_deref();
                    }
                    out.extend_from_slice(&rank.to_be_bytes());
                }
                ComputedKey(key, index) => {
                    let symbol = key
                        .get()
                        .ok_or_else(|| Diagnostic::unsupported("owner key was not resolved"))?;
                    if matches!(symbol, Symbol::Open(_)) {
                        out.push(1);
                        out.extend_from_slice(&(*index as u64).to_be_bytes());
                    } else {
                        out.push(2);
                        self.encode_symbol(symbol, &site.origin, &mut out)?;
                    }
                }
            }
            // DECISION(2026-12-26): Bound exact site paths by the checking budget. Why: nested local owner keys can double the encoded path at each site. Rejected: hashing a key path (collisions would change exact symbol identity).
            if out.len() > self.compiler.limits.steps {
                return Err(Diagnostic::limit("local site path byte limit exceeded")
                    .at(&(site.offset..site.offset)));
            }
        }
        Ok(out)
    }

    fn encode_symbol(
        &self,
        symbol: &Symbol,
        owner: &crate::syntax::Origin,
        out: &mut Vec<u8>,
    ) -> Result<()> {
        match symbol {
            Symbol::Text(text) => {
                out.push(b't');
                bytes(out, text.as_bytes());
            }
            Symbol::Bytes(value) => {
                out.push(b'b');
                bytes(out, value);
            }
            Symbol::Nat(value) => {
                out.push(b'n');
                let digits = match value {
                    Nat::Small(value) => value.to_le_bytes().to_vec(),
                    Nat::Large(value) => value.bytes().to_vec(),
                };
                let len = digits
                    .iter()
                    .rposition(|digit| *digit != 0)
                    .map_or(0, |i| i + 1);
                bytes(out, &digits[..len]);
            }
            Symbol::Local(id) => {
                out.push(b'l');
                let (origin, path) = self
                    .inputs
                    .sites
                    .get(id)
                    .ok_or_else(|| Diagnostic::unsupported("owner key has no local site"))?;
                // DECISION(2026-12-26): Encode a same-unit owner key relatively. Why: an anonymous exported entry must keep its path when imported by a unit ID. Rejected: embedding Entry or Unit in that key (the same site got different paths).
                match (owner, origin) {
                    (crate::syntax::Origin::Profile, crate::syntax::Origin::Profile)
                    | (crate::syntax::Origin::Entry, crate::syntax::Origin::Entry) => out.push(3),
                    (crate::syntax::Origin::Unit(a), crate::syntax::Origin::Unit(b)) if a == b => {
                        out.push(3)
                    }
                    (_, crate::syntax::Origin::Profile) => out.push(0),
                    (_, crate::syntax::Origin::Entry) => out.push(1),
                    (_, crate::syntax::Origin::Unit(unit)) => {
                        out.push(2);
                        bytes(out, unit.as_bytes());
                    }
                }
                bytes(out, path);
            }
            Symbol::Open(_) => {
                return Err(Diagnostic::unsupported("open owner key has no stable path"));
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax::Origin;
    use alloc::rc::Rc;
    extern crate std;

    #[test]
    fn long_definition_chain_drops_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(128 * 1024)
            .spawn(|| {
                for (binding, count) in [("x=0;", 8_191), ("x= @{};", 5_400)] {
                    let source = alloc::format!("{}0", binding.repeat(count));
                    crate::parser::parse(&source).unwrap();
                }
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn parser_limits_stored_site_paths_before_checking() {
        let mut source = alloc::string::String::new();
        for _ in 0..10 {
            source.push_str("\\ ");
            for _ in 0..16 {
                source.push_str("(_ : .std.core.Nat) ");
            }
            source.push_str("-> .std.core.Nat = ");
        }
        source.push_str("{ ");
        for _ in 0..110 {
            source.push_str("_ = @{}; ");
        }
        source.push_str("0 }");
        let error = crate::parser::parse(&source).unwrap_err();
        assert_eq!(error.kind, crate::ErrorKind::Limit);
        assert!(error.message.contains("source site path budget"), "{error}");
    }

    #[test]
    fn nested_ascriptions_keep_value_site_and_separate_annotation_sites() {
        let site = || Site {
            slot: Rc::default(),
            origin: Origin::Entry,
            offset: 0,
            path: Rc::default(),
        };
        let value = site();
        let inner = site();
        let outer = site();
        let term = |site: Site| Expr {
            span: 0..0,
            kind: Form::Local(site),
        };
        let expr = Expr {
            span: 0..0,
            kind: Form::Ascribe(
                Rc::new(Expr {
                    span: 0..0,
                    kind: Form::Ascribe(Rc::new(term(value.clone())), Rc::new(term(inner.clone()))),
                }),
                Rc::new(term(outer.clone())),
            ),
        };
        assign(&expr).unwrap();
        assert!(value.path.get().unwrap().is_empty());
        assert!(matches!(
            inner.path.get().unwrap().as_slice(),
            [Role(b't'), Index(1)]
        ));
        assert!(matches!(
            outer.path.get().unwrap().as_slice(),
            [Role(b't'), Index(0)]
        ));

        let wrapped_inner = site();
        let wrapped_outer = site();
        assign(&Expr {
            span: 0..0,
            kind: Form::Ascribe(
                Rc::new(Expr {
                    span: 0..0,
                    kind: Form::Block(
                        Vec::new(),
                        Some(Rc::new(Expr {
                            span: 0..0,
                            kind: Form::Ascribe(
                                Rc::new(term(site())),
                                Rc::new(term(wrapped_inner.clone())),
                            ),
                        })),
                    ),
                }),
                Rc::new(term(wrapped_outer.clone())),
            ),
        })
        .unwrap();
        assert_eq!(
            alloc::format!("{:?}", wrapped_inner.path.get()),
            alloc::format!("{:?}", inner.path.get())
        );
        assert_eq!(
            alloc::format!("{:?}", wrapped_outer.path.get()),
            alloc::format!("{:?}", outer.path.get())
        );
    }

    #[test]
    fn application_head_ascriptions_keep_annotation_sites_distinct() {
        let site = || Site {
            slot: Rc::default(),
            origin: Origin::Entry,
            offset: 0,
            path: Rc::default(),
        };
        let inner = site();
        let outer = site();
        let term = |site: Site| Expr {
            span: 0..0,
            kind: Form::Local(site),
        };
        let head = Expr {
            span: 0..0,
            kind: Form::Ascribe(
                Rc::new(Expr {
                    span: 0..0,
                    kind: Form::Block(
                        Vec::new(),
                        Some(Rc::new(Expr {
                            span: 0..0,
                            kind: Form::Ascribe(
                                Rc::new(term(site())),
                                Rc::new(term(inner.clone())),
                            ),
                        })),
                    ),
                }),
                Rc::new(term(outer.clone())),
            ),
        };
        assign(&Expr {
            span: 0..0,
            kind: Form::Apply(Rc::new(head), Rc::new(term(site()))),
        })
        .unwrap();
        assert!(matches!(
            outer.path.get().unwrap().as_slice(),
            [Role(b'A'), Role(b'h'), Role(b't'), Index(0), Index(0)]
        ));
        assert!(matches!(
            inner.path.get().unwrap().as_slice(),
            [Role(b'A'), Role(b'h'), Role(b't'), Index(0), Index(1)]
        ));
    }

    #[test]
    fn grouped_lambda_keeps_written_sites_distinct() {
        let site = || Site {
            slot: Rc::default(),
            origin: Origin::Entry,
            offset: 0,
            path: Rc::default(),
        };
        let sites = [site(), site(), site(), site()];
        let term = |site: &Site| Expr {
            span: 0..0,
            kind: Form::Local(site.clone()),
        };
        assign(&Expr {
            span: 0..0,
            kind: Form::Lambda(
                alloc::vec![(None, term(&sites[0])), (None, term(&sites[1]))],
                Rc::new(term(&sites[2])),
                Rc::new(term(&sites[3])),
            ),
        })
        .unwrap();
        let paths = sites.map(|site| alloc::format!("{:?}", site.path.get().unwrap()));
        for (i, left) in paths.iter().enumerate() {
            for right in &paths[i + 1..] {
                assert_ne!(left, right);
            }
        }
        let result = site();
        let body = site();
        assign(&Expr {
            span: 0..0,
            kind: Form::Lambda(Vec::new(), Rc::new(term(&result)), Rc::new(term(&body))),
        })
        .unwrap();
        assert!(result.path.get().is_some());
        assert!(body.path.get().is_some());
        assert_ne!(
            alloc::format!("{:?}", result.path.get()),
            alloc::format!("{:?}", body.path.get())
        );
    }

    #[test]
    fn nominal_result_ignores_block_wrappers_but_not_shadowed_bindings() {
        fn first_value(expr: &Expr) -> &Expr {
            let Form::Block(bindings, _) = &expr.kind else {
                panic!("expected a block")
            };
            let Binding::Define(_, _, value) = &bindings[0] else {
                panic!("expected a definition")
            };
            value
        }

        fn first_site(expr: &Expr) -> Site {
            let Form::Block(bindings, _) = &expr.kind else {
                panic!("expected a block")
            };
            let Binding::Define(_, _, value) = &bindings[0] else {
                panic!("expected a definition")
            };
            let mut value = value;
            while let Form::Block(_, Some(result)) = &value.kind {
                value = result;
            }
            let site = match &value.kind {
                Form::Row(Some(Identity::Local(site)), _)
                | Form::Enum(Some(Identity::Local(site)), _) => site,
                _ => panic!("expected a nominal type"),
            };
            site.clone()
        }

        let path = |site: &Site| alloc::format!("{:?}", site.path.get().unwrap());
        let direct = crate::parser::parse("T = &@{} {}; T").unwrap();
        let wrapped = crate::parser::parse("T = { &@{} {} }; T").unwrap();
        let unused = crate::parser::parse("T = { u = 0; &@{} {} }; T").unwrap();
        assert_eq!(path(&first_site(&direct)), path(&first_site(&wrapped)));
        assert_eq!(path(&first_site(&direct)), path(&first_site(&unused)));

        let enum_direct = crate::parser::parse("E = #@{} { C; }; E").unwrap();
        let enum_wrapped = crate::parser::parse("E = { #@{} { C; } }; E").unwrap();
        assert_eq!(
            path(&first_site(&enum_direct)),
            path(&first_site(&enum_wrapped))
        );

        let direct = crate::parser::parse("T = { x = &@{} {}; x }; T").unwrap();
        let wrapped = crate::parser::parse("T = { { x = &@{} {}; x } }; T").unwrap();
        let Form::Block(_, Some(inner)) = &first_value(&wrapped).kind else {
            panic!("expected a binding-free block")
        };
        assert_eq!(
            path(&first_site(first_value(&direct))),
            path(&first_site(inner))
        );

        let shadowed = crate::parser::parse("a = &@{} {}; { a = &@{} {}; a }").unwrap();
        let Form::Block(_, Some(inner)) = &shadowed.kind else {
            panic!("expected a block result")
        };
        assert_ne!(path(&first_site(&shadowed)), path(&first_site(inner)));
    }

    #[test]
    fn anonymous_sites_keep_their_slots_across_result_blocks() {
        fn paths(source: &str) -> Vec<alloc::string::String> {
            let unit = crate::parser::parse(source).unwrap();
            let Form::Block(definitions, _) = &unit.kind else {
                panic!("expected a unit")
            };
            let Binding::Define(_, _, value) = &definitions[0] else {
                panic!("expected a definition")
            };
            let mut body: &Expr = value;
            let mut paths = Vec::new();
            while let Form::Block(bindings, result) = &body.kind {
                for binding in bindings {
                    if let Binding::Define(
                        None,
                        _,
                        Expr {
                            kind: Form::Row(Some(Identity::Local(site)), _),
                            ..
                        },
                    ) = binding
                    {
                        paths.push(alloc::format!("{:?}", site.path.get().unwrap()));
                    }
                }
                let Some(next) = result else { break };
                body = next;
            }
            paths
        }
        let flat = paths("T = { _ = &@{} {}; _ = &@{} {}; 0 }; T");
        let nested = paths("T = { _ = &@{} {}; { _ = &@{} {}; 0 } }; T");
        assert_eq!(flat, nested);
        assert_eq!(flat.len(), 2);
        assert_ne!(flat[0], flat[1]);
    }
}
