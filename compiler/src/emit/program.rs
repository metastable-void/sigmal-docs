// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Lower checked pure terms to a scratch-backed runtime program.
use super::*;
use crate::kernel::Children;
mod runtime;
pub(crate) use runtime::program_ir;

#[derive(Clone, Debug)]
enum Expr {
    Var(Id),
    Word(u64),
    Nil,
    Cons(Id, Id),
    Lam(Id, Id),
    App(Id, Id),
    Case {
        subject: Id,
        nil: Id,
        cons: Id,
        byte: Id,
        tail: Id,
        answer: Option<Id>,
    },
}

impl Expr {
    fn children(&self) -> Vec<Id> {
        match *self {
            Self::Var(_) | Self::Word(_) | Self::Nil => Vec::new(),
            Self::Cons(a, b) | Self::App(a, b) => vec![a, b],
            Self::Lam(_, body) => vec![body],
            Self::Case {
                subject, nil, cons, ..
            } => vec![subject, nil, cons],
        }
    }
}

struct Program {
    terms: BTreeMap<Id, Expr>,
    root: Id,
    input: Id,
    kernel: Kernel,
}

impl Program {
    fn build(unit: &Checked) -> Result<Self> {
        if unit.has_contracts || unit.package_evidence {
            return Err(Diagnostic::unsupported(
                "a pure program export cannot carry ownership contracts",
            ));
        }
        let mut k = unit.kernel.clone();
        let list = k
            .sequences
            .as_ref()
            .ok_or_else(|| Diagnostic::unsupported("a pure byte-list program needs List"))?
            .list
            .value;
        let list_u8 = k.apply(list, U8, 0)?;
        let (head, parameters) = k.spine(list_u8)?;
        let family = k.family(head)?;
        let (nil, cons, parameter_count) = (
            family.index(&"Nil".into())?,
            family.index(&"Cons".into())?,
            family.parameters,
        );
        if parameters.len() != parameter_count {
            return Err(Diagnostic::unsupported("unsupported List U8 declaration"));
        }
        let Node::Pi {
            domain,
            var,
            result,
        } = *k.get(unit.result.ty)
        else {
            return Err(Diagnostic::unsupported(
                "a pure byte-list program needs a function",
            ));
        };
        if !k.equal(domain, list_u8, 0)? {
            return Err(Diagnostic::unsupported(
                "a pure byte-list program needs List U8 input",
            ));
        }
        let input = k.put(Node::Var)?;
        let output = k.replace(result, var, input, 0)?;
        if !k.equal(output, list_u8, 0)? {
            return Err(Diagnostic::unsupported(
                "a pure byte-list program needs List U8 output",
            ));
        }
        let root = k.apply(unit.result.value, input, 0)?;
        let mut terms = BTreeMap::new();
        let mut pending = vec![root];
        while let Some(id) = pending.pop() {
            k.spend(1)?;
            if terms.contains_key(&id) {
                continue;
            }
            let expr = Self::classify(&mut k, id, head, list_u8, &parameters, nil, cons)?;
            pending.extend(expr.children());
            terms.insert(id, expr);
        }
        Ok(Self {
            terms,
            root,
            input,
            kernel: k,
        })
    }

    fn classify(
        k: &mut Kernel,
        id: Id,
        list_head: Id,
        list_u8: Id,
        parameters: &[Id],
        nil: usize,
        cons: usize,
    ) -> Result<Expr> {
        if matches!(k.get(id), Node::App(..)) {
            let (head, args) = k.spine(id)?;
            if let Node::Constructor(owner, index) = *k.get(head)
                && k.equal(owner, list_head, 0)?
                && args.len() >= parameters.len()
            {
                for (&actual, &expected) in args.iter().zip(parameters) {
                    if !k.equal(actual, expected, 0)? {
                        return Err(Diagnostic::unsupported(
                            "a pure program has a List constructor at another type",
                        ));
                    }
                }
                if index == nil && args.len() == parameters.len() {
                    return Ok(Expr::Nil);
                }
                if index == cons && args.len() == parameters.len() + 2 {
                    return Ok(Expr::Cons(
                        args[parameters.len()],
                        args[parameters.len() + 1],
                    ));
                }
            }
        }
        match k.get(id).clone() {
            Node::Var => Ok(Expr::Var(id)),
            Node::Word(_, bits) => Ok(Expr::Word(bits)),
            Node::Lam { var, body } => Ok(Expr::Lam(var, body)),
            Node::App(f, x) => Ok(Expr::App(f, x)),
            Node::Cases { subject, elim } if k.equal(elim.family, list_u8, 0)? => {
                if elim.arms.len() != 2 {
                    return Err(Diagnostic::unsupported(
                        "a pure byte-list program needs Nil and Cons arms",
                    ));
                }
                let nil_arm = k.force_arm(elim.arms[nil], 0)?;
                let mut cons_arm = k.force_arm(elim.arms[cons], 0)?;
                let mut binders = Vec::new();
                for _ in 0..2 + usize::from(elim.recursive) {
                    let Node::Lam { var, body } = *k.get(cons_arm) else {
                        return Err(Diagnostic::unsupported(
                            "a pure byte-list program has an incomplete Cons arm",
                        ));
                    };
                    binders.push(var);
                    cons_arm = body;
                }
                if elim.recursive {
                    let children = k.children(list_u8, cons, &binders[..2], 0)?;
                    if !matches!(children.as_slice(), [(_, Children::Leaf(item))] if item.value == binders[1])
                    {
                        return Err(Diagnostic::unsupported(
                            "a pure byte-list program needs one direct recursive tail",
                        ));
                    }
                }
                Ok(Expr::Case {
                    subject,
                    nil: nil_arm,
                    cons: cons_arm,
                    byte: binders[0],
                    tail: binders[1],
                    answer: if elim.recursive {
                        Some(binders[2])
                    } else {
                        None
                    },
                })
            }
            // shortcut: this first runtime handles structural List U8 terms; add checked term cases when an export needs them.
            _ => Err(Diagnostic::unsupported(
                "a pure byte-list program contains an unsupported runtime term",
            )),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Compiler;

    #[test]
    fn reverse_has_only_generic_runtime_terms() {
        let unit = Compiler::new()
            .check(include_bytes!(
                "../../../book/src/examples/program-reverse.sigmal"
            ))
            .unwrap();
        let program = Program::build(&unit).unwrap();
        assert!(program.terms.contains_key(&program.root));
        assert!(program.terms.values().any(|expr| matches!(
            expr,
            Expr::Case {
                answer: Some(_),
                ..
            }
        )));
        assert!(
            program
                .terms
                .values()
                .any(|expr| matches!(expr, Expr::Cons(..)))
        );
        assert!(
            program
                .terms
                .values()
                .any(|expr| matches!(expr, Expr::Var(id) if *id == program.input))
        );
    }
}
