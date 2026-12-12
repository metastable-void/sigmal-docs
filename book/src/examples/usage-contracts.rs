//! A call-site model of published usage contracts.
//! Run with `rustc --edition=2021 --test usage-contracts.rs -o check-usage && ./check-usage`.
// shortcut: straight-line callers and whole-value loans only; byte ranges,
// branches, and closures follow the chapter's rules without a model here.
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, PartialEq, PartialOrd)]
enum Access {
    Shared,
    Exclusive,
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Use {
    Static, // mentioned in types only
    Copy,
    Borrow(Access),
    Move,
}

#[derive(Clone, Debug, PartialEq)]
struct Loan {
    from: usize, // parameter position, counted from zero
    access: Access,
}

#[derive(Clone, Debug, Default, PartialEq)]
struct Outcome {
    retains: Vec<Loan>, // loans the result holds until it is released
    keeps: Vec<usize>,  // moved parameters that stay with the caller on this path
}

#[derive(Clone, Debug, PartialEq)]
struct Contract {
    uses: Vec<Use>,
    success: Outcome,
    failure: Outcome,
}

/// A producer checks this before it publishes a contract.
fn well_formed(c: &Contract) -> Result<(), &'static str> {
    for outcome in [&c.success, &c.failure] {
        for loan in &outcome.retains {
            match c.uses.get(loan.from) {
                Some(Use::Borrow(access)) if loan.access <= *access => {}
                Some(Use::Borrow(_)) => return Err("a result retains more access than its parameter borrows"),
                Some(_) => return Err("a result retains a parameter that the call does not borrow"),
                None => return Err("a loan names a missing parameter"),
            }
        }
        for kept in &outcome.keeps {
            if c.uses.get(*kept) != Some(&Use::Move) {
                return Err("an outcome keeps a parameter that the call does not move");
            }
        }
    }
    Ok(())
}

#[derive(Clone, Debug, Default)]
struct Caller {
    moved: BTreeMap<&'static str, bool>,
    copyable: Vec<&'static str>,
    loans: Vec<(&'static str, &'static str, Access)>, // owner, holder, access
}

impl Caller {
    fn own(&mut self, name: &'static str) {
        self.moved.insert(name, false);
    }

    fn live(&self, name: &str) -> Result<(), String> {
        match self.moved.get(name) {
            Some(false) => Ok(()),
            Some(true) => Err(format!("{name} was moved")),
            None => Err(format!("{name} is not bound")),
        }
    }

    /// Requires that no live loan on `owner` conflicts with a new access.
    fn free(&self, owner: &str, wanted: Access) -> Result<(), String> {
        match self.loans.iter().find(|l| l.0 == owner && (wanted == Access::Exclusive || l.2 == Access::Exclusive)) {
            Some((_, holder, _)) => Err(format!("{owner} is borrowed by {holder}")),
            None => Ok(()),
        }
    }

    /// Checks one call and returns the caller's state on success and on failure.
    fn call(&self, c: &Contract, args: &[&'static str], result: &'static str) -> Result<(Caller, Caller), String> {
        assert_eq!(c.uses.len(), args.len());
        let mut during = self.clone();
        // Check the arguments in order. A loan made for the call lasts until it returns.
        for (arg, usage) in args.iter().zip(&c.uses) {
            match usage {
                Use::Static => continue,
                Use::Copy if !self.copyable.contains(arg) => return Err(format!("{arg} is not copyable")),
                Use::Copy => during.free(arg, Access::Shared)?,
                Use::Borrow(access) => {
                    during.free(arg, *access)?;
                    during.loans.push((*arg, "the call", *access));
                }
                Use::Move => during.free(arg, Access::Exclusive)?,
            }
            during.live(arg)?;
            if *usage == Use::Move {
                during.moved.insert(*arg, true);
            }
        }
        during.loans.retain(|l| l.1 != "the call");
        let after = |outcome: &Outcome| {
            let mut state = during.clone();
            state.own(result);
            for loan in &outcome.retains {
                state.loans.push((args[loan.from], result, loan.access));
            }
            for kept in &outcome.keeps {
                state.moved.insert(args[*kept], false);
            }
            state
        };
        Ok((after(&c.success), after(&c.failure)))
    }

    /// Moving a value into a new binding carries the loans it holds.
    fn rename(&mut self, from: &'static str, to: &'static str) -> Result<(), String> {
        self.live(from)?;
        self.free(from, Access::Exclusive)?;
        self.moved.insert(from, true);
        self.own(to);
        self.loans.iter_mut().filter(|l| l.1 == from).for_each(|l| l.1 = to);
        Ok(())
    }

    fn release(&mut self, name: &'static str) -> Result<(), String> {
        self.live(name)?;
        self.free(name, Access::Exclusive)?;
        self.moved.insert(name, true);
        self.loans.retain(|l| l.1 != name);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use Access::{Exclusive, Shared};

    fn contract(uses: &[Use], retains: &[(usize, Access)]) -> Contract {
        let retains = retains.iter().map(|&(from, access)| Loan { from, access }).collect();
        Contract { uses: uses.to_vec(), success: Outcome { retains, keeps: vec![] }, failure: Outcome::default() }
    }

    fn owner(names: &[&'static str]) -> Caller {
        let mut caller = Caller::default();
        names.iter().for_each(|n| caller.own(n));
        caller
    }

    #[test]
    fn a_deferred_write_keeps_its_exclusive_loan() {
        let defer_write = contract(&[Use::Borrow(Exclusive)], &[(0, Exclusive)]);
        let write = contract(&[Use::Borrow(Exclusive)], &[]);
        well_formed(&defer_write).unwrap();
        let (mut caller, _) = owner(&["byte"]).call(&defer_write, &["byte"], "action").unwrap();
        assert_eq!(caller.call(&write, &["byte"], "done").unwrap_err(), "byte is borrowed by action");
        caller.rename("action", "next").unwrap();
        assert_eq!(caller.call(&write, &["byte"], "done").unwrap_err(), "byte is borrowed by next");
        assert_eq!(caller.rename("byte", "elsewhere").unwrap_err(), "byte is borrowed by next");
        caller.release("next").unwrap();
        caller.call(&write, &["byte"], "done").unwrap();
        // A write that borrows only for the call leaves no loan behind.
        let (after, _) = owner(&["byte"]).call(&write, &["byte"], "first").unwrap();
        after.call(&write, &["byte"], "second").unwrap();
    }

    #[test]
    fn a_view_with_one_or_two_possible_sources() {
        let consume = contract(&[Use::Move], &[]);
        let read = contract(&[Use::Borrow(Shared)], &[]);
        let either = contract(&[Use::Borrow(Shared), Use::Borrow(Shared)], &[(0, Shared), (1, Shared)]);
        let (mut caller, _) = owner(&["a", "b"]).call(&either, &["a", "b"], "view").unwrap();
        caller.call(&read, &["a"], "x").unwrap();
        for source in ["a", "b"] {
            assert_eq!(caller.call(&consume, &[source], "gone").unwrap_err(), format!("{source} is borrowed by view"));
        }
        caller.release("view").unwrap();
        caller.call(&consume, &["b"], "gone").unwrap();
        // A contract that names the first source leaves the second free at once.
        let first = contract(&[Use::Borrow(Shared), Use::Borrow(Shared)], &[(0, Shared)]);
        let (caller, _) = owner(&["a", "b"]).call(&first, &["a", "b"], "view").unwrap();
        caller.call(&consume, &["b"], "gone").unwrap();
        assert_eq!(caller.call(&consume, &["a"], "gone").unwrap_err(), "a is borrowed by view");
    }

    #[test]
    fn moves_copies_and_static_mentions() {
        let consume = contract(&[Use::Move], &[]);
        let (caller, _) = owner(&["h"]).call(&consume, &["h"], "r").unwrap();
        assert_eq!(caller.call(&consume, &["h"], "again").unwrap_err(), "h was moved");
        // A type-level mention of the moved handle costs no access.
        caller.call(&contract(&[Use::Static], &[]), &["h"], "stamp").unwrap();
        let both = contract(&[Use::Move, Use::Borrow(Shared)], &[]);
        assert_eq!(owner(&["h"]).call(&both, &["h", "h"], "r").unwrap_err(), "h was moved");
        let pair = contract(&[Use::Borrow(Exclusive), Use::Borrow(Shared)], &[]);
        assert_eq!(owner(&["h"]).call(&pair, &["h", "h"], "r").unwrap_err(), "h is borrowed by the call");
        let twice = contract(&[Use::Copy, Use::Copy], &[]);
        assert_eq!(owner(&["h"]).call(&twice, &["h", "h"], "r").unwrap_err(), "h is not copyable");
        let mut stamps = owner(&["s"]);
        stamps.copyable.push("s");
        let (after, _) = stamps.call(&twice, &["s", "s"], "r").unwrap();
        after.call(&twice, &["s", "s"], "again").unwrap();
    }

    #[test]
    fn a_failed_reserve_leaves_the_buffer_with_its_caller() {
        let consume = contract(&[Use::Move], &[]);
        let mut reserve = contract(&[Use::Move], &[]);
        reserve.failure.keeps.push(0);
        well_formed(&reserve).unwrap();
        let (grown, failed) = owner(&["buffer"]).call(&reserve, &["buffer"], "result").unwrap();
        assert_eq!(grown.call(&consume, &["buffer"], "x").unwrap_err(), "buffer was moved");
        failed.call(&consume, &["buffer"], "x").unwrap();
    }

    #[test]
    fn contracts_a_producer_cannot_publish() {
        let cases = [
            (contract(&[Use::Move], &[(0, Shared)]), "does not borrow"),
            (contract(&[Use::Borrow(Shared)], &[(0, Exclusive)]), "more access"),
            (contract(&[Use::Borrow(Shared)], &[(1, Shared)]), "missing parameter"),
        ];
        for (c, message) in cases {
            assert!(well_formed(&c).unwrap_err().contains(message));
        }
        let mut keeps = contract(&[Use::Borrow(Shared)], &[]);
        keeps.failure.keeps.push(0);
        assert!(well_formed(&keeps).unwrap_err().contains("does not move"));
    }
}
