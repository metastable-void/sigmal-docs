// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Check the declarations behind the three compact families before any
//! caller can use their constructors, literals or machine comparisons.
use super::*;

const NATURALS: &str = include_str!("../../../book/src/examples/nat-profile.sigmal");
const NULLARY: &str = include_str!("../../../book/src/examples/bool-unit-profile.sigmal");

pub(crate) fn check(kernel: &mut Kernel) -> Result<[(Id, Id); 3]> {
    let compiler = Compiler::new();
    let mut checker = Checker::new(&compiler, kernel);
    checker.load_symbols()?;
    checker
        .base_families(NATURALS, NULLARY)
        .map_err(numeral::profile_error)
}

impl Checker<'_> {
    fn base_families(&mut self, naturals: &str, nullary: &str) -> Result<[(Id, Id); 3]> {
        let numbers = parser::parse(naturals)?;
        let exported = self.term(&numbers, &mut Env::default(), None, 0)?;
        let nat = self.field(exported, &"T".into())?;
        self.check_base_family(NAT, &numbers, "Nat", nat)?;

        let flags = parser::parse(nullary)?;
        let exported = self.term(&flags, &mut Env::default(), None, 0)?;
        let boolean = self.field(exported, &"Bool".into())?;
        let singleton = self.field(exported, &"Unit".into())?;
        self.check_base_family(BOOL, &flags, "Bool", boolean)?;
        self.check_base_family(UNIT_TYPE, &flags, "Unit", singleton)?;
        let unit = self.field(exported, &"unit".into())?;
        let expected = self.field(singleton, &"unit".into())?;
        if !self.kernel.equal(unit.ty, singleton.value, 0)?
            || !self.kernel.equal(unit.value, expected.value, 0)?
        {
            return Err(Diagnostic::new(0..0, "wrong standard unit value"));
        }
        Ok([
            (NAT, nat.value),
            (BOOL, boolean.value),
            (UNIT_TYPE, singleton.value),
        ])
    }

    pub(super) fn check_base_family(
        &mut self,
        compact: Id,
        source: &Expr,
        name: &str,
        item: Item,
    ) -> Result<()> {
        let invalid = || Diagnostic::new(0..0, format!("invalid standard {name} declaration"));
        let key = declared_site(source, name).ok_or_else(invalid)?;
        let k = &mut self.kernel;
        let Node::App(head, supplied) = *k.get(item.value) else {
            return Err(invalid());
        };
        if !k.equal(item.ty, TYPE, 0)? || !k.equal(key, supplied, 0)? {
            return Err(invalid());
        }

        // Expand the compact table under a fresh uniform brand. Comparing
        // just the constructors at one concrete brand could hide a changed
        // recursive occurrence or a stored field in place of a parameter.
        let sym = k.key_profile()?.sym;
        let mut expected = k.family(compact)?.clone();
        expected.expansion = None;
        expected.parameters = 1;
        expected.head_type = k.arrows(&[sym], expected.head_type)?;
        let var = k.put(Node::Var)?;
        let instance = k.apply(expected.self_var, var, 0)?;
        for (_, signature) in &mut expected.constructors {
            let body = k.replace(*signature, expected.self_var, instance, 0)?;
            *signature = k.products(&[(var, sym)], body)?;
        }
        let expected = k.put(Node::Family(alloc::boxed::Box::new(expected)))?;
        if !k.equal(head, expected, 0)? {
            return Err(invalid());
        }
        Ok(())
    }
}

// Resolve the profile's defining binding independently of the exported
// value. An alias can forward this site. A fresh copy in the same unit cannot.
fn declared_site(source: &Expr, name: &str) -> Option<Id> {
    let Form::Block(bindings, _) = &source.kind else {
        return None;
    };
    bindings.iter().find_map(|binding| {
        let Binding::Define(Some(key), _, expr) = binding else {
            return None;
        };
        if matches!(&key.name, Identity::Text(text) if text == name)
            && let Form::Enum(Some(Identity::Local(site)), _) = &expr.kind
        {
            return site.slot.get().copied();
        }
        None
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn profile_roles_require_the_designated_site_and_the_whole_signature() -> Result<()> {
        let compiler = Compiler::new();
        let mut k = Kernel::new(compiler.limits)?;
        let mut checker = Checker::new(&compiler, &mut k);
        let reordered = NATURALS.replace("Zero; S(prev : Nat);", "S(n : Nat); Zero;");
        let reversed = NULLARY.replace("False; True;", "True; False;");
        checker.base_families(&reordered, &reversed)?;
        // Each candidate is well typed on its own. Only comparison with
        // the profile can reject a fresh copy or a change to a role.
        for source in [
            NATURALS.replace("T = Alias", "T = Copy"),
            NATURALS.replace("Nat = #@{}", "Nat = #"),
            NATURALS.replace("Nat = #@{}", "Nat = #@ Label"),
            "Nat = #@{} { Zero(prev : Nat); S; }; &{ T = Nat; }".into(),
            "Nat = #@{} { Zero; S(n : Nat)(m : Nat); }; &{ T = Nat; }".into(),
            "Nat = #@{} { Zero; Succ(n : Nat); }; &{ T = Nat; }".into(),
            "Nat = #@{} { Zero; S(n : Nat); More; }; &{ T = Nat; }".into(),
            "K = #{}; Nat = #@{} { Zero; S(n : K); }; &{ T = Nat; }".into(),
        ] {
            compiler.check(source.as_bytes())?;
            let err = checker.base_families(&source, NULLARY).unwrap_err();
            assert_eq!(err.message, "invalid standard Nat declaration", "{source}");
        }
        for source in [
            NULLARY.replace("True;", "Other;"),
            NULLARY.replace("True;", "True(x : Bool);"),
            NULLARY.replace("Unit = #@{}", "Unit = #"),
            NULLARY.replace("unit = unit;", "unit = Bool.True;"),
            format!(
                "Copy = #@{{}} {{ False; True; }}; {}",
                NULLARY.replace("Bool = Bool;", "Bool = Copy;")
            ),
        ] {
            compiler.check(source.as_bytes())?;
            let err = checker.base_families(NATURALS, &source).unwrap_err();
            assert!(err.message.contains("standard"), "{source}: {err}");
        }
        Ok(())
    }

    #[test]
    fn every_compact_family_has_a_distinct_closed_local_brand() -> Result<()> {
        let mut k = Kernel::new(crate::Limits::default())?;
        let mut sites = alloc::collections::BTreeSet::new();
        for compact in [NAT, BOOL, UNIT_TYPE] {
            let expanded = k.family(compact)?.expansion.unwrap();
            assert!(k.free_variables(expanded)?.is_empty());
            let Node::App(head, brand) = *k.get(expanded) else {
                panic!("expected a family applied to its brand")
            };
            assert_eq!(k.family(head)?.parameters, 1);
            let Some(Symbol::Local(site)) = k.symbol(brand)? else {
                panic!("expected a local brand")
            };
            assert!(sites.insert(site));
        }
        Ok(())
    }
}
