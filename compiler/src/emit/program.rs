// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Lower checked pure terms to a scratch-backed runtime program.
use super::*;
use crate::kernel::{Children, word_type};
mod runtime;
pub(crate) use runtime::program_ir;

#[derive(Clone, Debug)]
enum Expr {
    Var(Id),
    Word(u64),
    Construct {
        tag: usize,
        fields: Vec<Id>,
        nullary: Option<usize>,
    },
    Lam(Id, Id),
    App(Id, Id),
    Scalar {
        term: Id,
        ty: Id,
        inputs: Vec<(Id, Id)>,
    },
    BoolCase {
        subject: Id,
        no: Id,
        yes: Id,
    },
    Case {
        subject: Id,
        arms: Vec<CaseArm>,
        nullary: Vec<usize>,
        recursive: Option<(usize, usize)>,
    },
}

#[derive(Clone, Debug)]
struct CaseArm {
    body: Id,
    fields: Vec<Id>,
    answer: Option<Id>,
}

impl Expr {
    fn children(&self) -> Vec<Id> {
        match *self {
            Self::Var(_) | Self::Word(_) | Self::Scalar { .. } => Vec::new(),
            Self::Construct { ref fields, .. } => fields.clone(),
            Self::App(a, b) => vec![a, b],
            Self::Lam(_, body) => vec![body],
            Self::BoolCase { subject, no, yes } => vec![subject, no, yes],
            Self::Case {
                subject, ref arms, ..
            } => {
                let mut children = vec![subject];
                children.extend(arms.iter().map(|arm| arm.body));
                children
            }
        }
    }
}

struct Program {
    terms: BTreeMap<Id, Expr>,
    root: Id,
    input: Id,
    list_cons: usize,
    kernel: Kernel,
}

impl Program {
    fn build(unit: &Checked) -> Result<Self> {
        if unit.has_contracts || unit.package_evidence {
            return Err(Diagnostic::unsupported(
                "a pure program export cannot carry ownership contracts or package evidence",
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
            let expr = Self::classify(&mut k, id, list_u8, nil, cons)?;
            pending.extend(expr.children());
            terms.insert(id, expr);
        }
        Ok(Self {
            terms,
            root,
            input,
            list_cons: cons,
            kernel: k,
        })
    }

    fn family_fields(k: &Kernel, head: Id) -> Result<Vec<usize>> {
        let def = k.family(head)?;
        let mut result = def.head_type;
        for _ in 0..def.parameters {
            let Node::Pi { result: next, .. } = *k.get(result) else {
                return Err(Diagnostic::unsupported(
                    "a pure program needs an unindexed family",
                ));
            };
            result = next;
        }
        if !matches!(k.get(result), Node::Sort(_)) {
            return Err(Diagnostic::unsupported(
                "a pure program needs an unindexed family",
            ));
        }
        def.constructors
            .iter()
            .map(|(_, signature)| {
                let mut term = *signature;
                let mut arity = 0usize;
                while let Node::Pi { result, .. } = *k.get(term) {
                    arity += 1;
                    term = result;
                }
                let fields = arity.checked_sub(def.parameters).ok_or_else(|| {
                    Diagnostic::unsupported("a pure program has an incomplete constructor")
                })?;
                if fields > 64 {
                    return Err(Diagnostic::unsupported(
                        "a pure program constructor exceeds 64 fields",
                    ));
                }
                Ok(fields)
            })
            .collect()
    }

    fn classify(k: &mut Kernel, id: Id, list_u8: Id, nil: usize, cons: usize) -> Result<Expr> {
        if matches!(k.get(id), Node::App(..) | Node::Constructor(..)) {
            let (head, args) = k.spine(id)?;
            if let Node::Constructor(owner, index) = *k.get(head) {
                if owner == BOOL && args.is_empty() {
                    return Ok(Expr::Word(index as u64));
                }
                if owner == NAT || owner == BOOL {
                    return Err(Diagnostic::unsupported(
                        "a pure program has an unsupported constructor",
                    ));
                }
                let (uniform, counts) = {
                    let def = k.family(owner)?;
                    (def.parameters, Self::family_fields(k, owner)?)
                };
                let fields = *counts.get(index).ok_or_else(|| {
                    Diagnostic::unsupported("a pure program has an unknown constructor")
                })?;
                if args.len() != uniform + fields {
                    return Err(Diagnostic::unsupported(
                        "a pure program needs a fully applied constructor",
                    ));
                }
                let nullary =
                    (fields == 0).then(|| counts[..index].iter().filter(|&&n| n == 0).count());
                return Ok(Expr::Construct {
                    tag: index,
                    fields: args[uniform..].to_vec(),
                    nullary,
                });
            }
        }
        match k.get(id).clone() {
            Node::Var => Ok(Expr::Var(id)),
            Node::Word(_, bits) => Ok(Expr::Word(bits)),
            Node::Lam { var, body } => Ok(Expr::Lam(var, body)),
            Node::App(f, _) if matches!(k.get(f), Node::Cast(..)) => {
                let Node::Cast(_, dest) = *k.get(f) else {
                    unreachable!()
                };
                Ok(Expr::Scalar {
                    term: id,
                    ty: dest,
                    inputs: Self::scalar_inputs(k, id, dest)?,
                })
            }
            Node::App(f, x) => Ok(Expr::App(f, x)),
            Node::Binary(op, ..) => Ok(Expr::Scalar {
                term: id,
                ty: op.result(),
                inputs: Self::scalar_inputs(k, id, op.result())?,
            }),
            Node::Cases { subject, elim } if elim.family == BOOL && !elim.recursive => {
                if elim.arms.len() != 2 {
                    return Err(Diagnostic::unsupported(
                        "a pure program needs both Bool arms",
                    ));
                }
                Ok(Expr::BoolCase {
                    subject,
                    no: k.force_arm(elim.arms[bool_index(false)], 0)?,
                    yes: k.force_arm(elim.arms[bool_index(true)], 0)?,
                })
            }
            Node::Cases { subject, elim } => {
                let (head, params) = k.spine(elim.family)?;
                if head == NAT || head == BOOL {
                    return Err(Diagnostic::unsupported(
                        "a pure program has an unsupported match",
                    ));
                }
                let (uniform, counts) = {
                    let def = k.family(head)?;
                    (def.parameters, Self::family_fields(k, head)?)
                };
                if params.len() != uniform || counts.len() != elim.arms.len() {
                    return Err(Diagnostic::unsupported(
                        "a pure program has an incomplete match",
                    ));
                }
                let recursive = if elim.recursive {
                    if !k.equal(elim.family, list_u8, 0)? || counts[cons] != 2 || counts[nil] != 0 {
                        return Err(Diagnostic::unsupported(
                            "a pure program needs one direct recursive List U8 tail",
                        ));
                    }
                    Some((cons, 1))
                } else {
                    None
                };
                let mut arms = Vec::new();
                for (index, (&arm, &count)) in elim.arms.iter().zip(&counts).enumerate() {
                    let mut body = k.force_arm(arm, 0)?;
                    let mut binders = Vec::new();
                    for _ in 0..count + usize::from(recursive.is_some_and(|(c, _)| c == index)) {
                        let Node::Lam { var, body: next } = *k.get(body) else {
                            return Err(Diagnostic::unsupported(
                                "a pure program has an incomplete match arm",
                            ));
                        };
                        binders.push(var);
                        body = next;
                    }
                    if recursive.is_some_and(|(c, _)| c == index) {
                        let children = k.children(list_u8, cons, &binders[..count], 0)?;
                        if !matches!(children.as_slice(), [(_, Children::Leaf(item))] if item.value == binders[1])
                        {
                            return Err(Diagnostic::unsupported(
                                "a pure byte-list program needs one direct recursive tail",
                            ));
                        }
                    }
                    let answer = recursive
                        .filter(|(c, _)| *c == index)
                        .map(|_| binders.pop().expect("recursive arm has an answer"));
                    arms.push(CaseArm {
                        body,
                        fields: binders,
                        answer,
                    });
                }
                let nullary = counts
                    .iter()
                    .enumerate()
                    .filter_map(|(i, &n)| (n == 0).then_some(i))
                    .collect();
                Ok(Expr::Case {
                    subject,
                    arms,
                    nullary,
                    recursive,
                })
            }
            // shortcut: this runtime stores word-sized fields only; extend its checked term cases when an export needs more.
            _ => Err(Diagnostic::unsupported(
                "a pure byte-list program contains an unsupported runtime term",
            )),
        }
    }

    fn scalar_inputs(k: &mut Kernel, root: Id, ty: Id) -> Result<Vec<(Id, Id)>> {
        let mut pending = vec![(root, ty)];
        let mut seen = BTreeMap::new();
        let mut inputs = BTreeMap::new();
        while let Some((id, expected)) = pending.pop() {
            k.spend(1)?;
            if let Some(previous) = seen.insert(id, expected) {
                if previous != expected {
                    return Err(Diagnostic::unsupported(
                        "a scalar has inconsistent operand types",
                    ));
                }
                continue;
            }
            match *k.get(id) {
                Node::Var => {
                    inputs.insert(id, expected);
                }
                Node::Word(actual, _) if actual == expected => {}
                Node::Constructor(BOOL, i)
                    if expected == BOOL && (i == bool_index(false) || i == bool_index(true)) => {}
                Node::Binary(op, a, b) if op.result() == expected => {
                    pending.extend([(a, op.input), (b, op.input)]);
                }
                Node::Cases { ref elim, .. }
                    if elim.family == BOOL && !elim.recursive && elim.arms.len() == 2 =>
                {
                    let choice = Choice::find(k, id)?;
                    pending.extend([
                        (choice.subject, BOOL),
                        (choice.yes, expected),
                        (choice.no, expected),
                    ]);
                }
                Node::App(f, arg) if matches!(k.get(f), Node::Cast(..)) => {
                    let Node::Cast(source, dest) = *k.get(f) else {
                        unreachable!()
                    };
                    // shortcut: accept only casts emitted exactly by emit_value; extend both lists together.
                    let widths = (word_type(source), word_type(dest));
                    let supported = match widths {
                        (Some(from), Some(to)) if from.bits == to.bits => true,
                        (Some(_), Some(_)) => matches!(
                            (source, dest),
                            (U8, U32)
                                | (U32, U8)
                                | (U16, U32)
                                | (U32, U16)
                                | (U32, U64)
                                | (U64, U32)
                                | (I8, I32)
                                | (I16, I32)
                                | (I32, I64)
                        ),
                        _ => false,
                    };
                    if !supported || dest != expected {
                        return Err(Diagnostic::unsupported(
                            "a pure program contains an unsupported scalar cast",
                        ));
                    }
                    pending.push((arg, source));
                }
                _ => {
                    return Err(Diagnostic::unsupported(
                        "a pure program contains an unsupported scalar operand",
                    ));
                }
            }
        }
        Ok(inputs.into_iter().collect())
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
                recursive: Some(_),
                ..
            }
        )));
        assert!(
            program
                .terms
                .values()
                .any(|expr| matches!(expr, Expr::Construct { fields, .. } if fields.len() == 2))
        );
        assert!(
            program
                .terms
                .values()
                .any(|expr| matches!(expr, Expr::Var(id) if *id == program.input))
        );
    }
}
