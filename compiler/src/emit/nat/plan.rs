// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! A post-order plan for checked runtime natural-number expressions.
use super::*;

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(super) enum NatOp {
    Input(usize),
    Constant(Vec<u8>),
    Linear {
        left: usize,
        scale: u32,
        right: Option<usize>,
        offset: u64,
    },
    Product(usize, usize),
    Subtract(usize, usize),
    Choice(usize, usize, usize),
}

pub(super) struct NatPlan {
    pub ops: Vec<NatOp>,
    pub result: usize,
}

enum Shape {
    Constant(Vec<u8>),
    Linear {
        left: Id,
        scale: u32,
        right: Option<Id>,
        offset: u64,
    },
    Product(Id, Id),
    Subtract(Id, Id),
    Choice(Id, Id, Id),
}

impl Shape {
    fn children(&self) -> Vec<Id> {
        match *self {
            Self::Constant(_) => Vec::new(),
            Self::Linear { left, right, .. } => right.map_or_else(|| vec![left], |r| vec![left, r]),
            Self::Product(a, b) | Self::Subtract(a, b) => vec![a, b],
            Self::Choice(subject, zero, successor) => vec![subject, zero, successor],
        }
    }

    fn op(self, slots: &BTreeMap<Id, usize>) -> NatOp {
        let slot = |id| slots[&id];
        match self {
            Self::Constant(bytes) => NatOp::Constant(bytes),
            Self::Linear {
                left,
                scale,
                right,
                offset,
            } => NatOp::Linear {
                left: slot(left),
                scale,
                right: right.map(slot),
                offset,
            },
            Self::Product(a, b) => {
                let (a, b) = (slot(a), slot(b));
                NatOp::Product(a.min(b), a.max(b))
            }
            Self::Subtract(a, b) => NatOp::Subtract(slot(a), slot(b)),
            Self::Choice(subject, zero, successor) => {
                NatOp::Choice(slot(subject), slot(zero), slot(successor))
            }
        }
    }
}

fn shape(k: &mut Kernel, id: Id) -> Result<Option<Shape>> {
    if let Node::Natural(n) = k.get(id) {
        return Ok(Some(Shape::Constant(n.to_bytes())));
    }
    let (base, count) = k.open_successors(id);
    if base != id {
        let offset = u64::try_from(count)
            .map_err(|_| Diagnostic::unsupported("buffered Nat offset exceeds U64"))?;
        return Ok(Some(Shape::Linear {
            left: uniform_match(k, base)?,
            scale: 1,
            right: None,
            offset,
        }));
    }
    if let Some((subject, seed, scale)) = k.fixed_fold(id) {
        return Ok(Some(Shape::Linear {
            left: uniform_match(k, subject)?,
            scale,
            right: Some(uniform_match(k, seed)?),
            offset: 0,
        }));
    }
    // DECISION(2026-12-29): Lower an applied carried Nat fold through the byte plan. Why: its checked step preserves the argument and adds a fixed stride. Rejected: a second recurrence detector (duplicate proof).
    if let Node::App(function, arg) = *k.get(id)
        && let Some((subject, zero, scale)) = k.carried_successor_fold(function)
    {
        let seed = k.apply(zero, arg, 0)?;
        return Ok(Some(Shape::Linear {
            left: uniform_match(k, subject)?,
            scale,
            right: Some(uniform_match(k, seed)?),
            offset: 0,
        }));
    }
    if let Some((a, b)) = k.product_parts(id) {
        return Ok(Some(Shape::Product(
            uniform_match(k, a)?,
            uniform_match(k, b)?,
        )));
    }
    if let Some((a, b)) = k.subtraction_parts(id) {
        return Ok(Some(Shape::Subtract(
            uniform_match(k, a)?,
            uniform_match(k, b)?,
        )));
    }
    let predecessor_subject = match k.get(id) {
        Node::Cases { subject, .. } if k.plain_predecessor(id, *subject) => Some(*subject),
        _ => None,
    };
    if let Some(subject) = predecessor_subject {
        let one = k.natural(crate::kernel::Nat::Small(1))?;
        return Ok(Some(Shape::Subtract(uniform_match(k, subject)?, one)));
    }
    if let Some((subject, zero, successor)) = k.split_nat_match(id)? {
        return Ok(Some(Shape::Choice(
            uniform_match(k, subject)?,
            uniform_match(k, zero)?,
            uniform_match(k, successor)?,
        )));
    }
    Ok(None)
}

// DECISION(2026-12-26): Build a checked Nat operation DAG in post-order with an explicit stack. Why: deep total folds must not consume the compiler host stack.
pub(super) fn build(k: &mut Kernel, value: Id, inputs: &[Id]) -> Result<Option<NatPlan>> {
    let root = uniform_match(k, value)?;
    // shortcut: a direct input uses the existing overlap-safe fast path; plan copies go forward.
    if inputs.contains(&root) {
        return Ok(None);
    }
    let mut ops = inputs
        .iter()
        .enumerate()
        .map(|(index, _)| NatOp::Input(index))
        .collect::<Vec<_>>();
    let mut slots = inputs
        .iter()
        .enumerate()
        .map(|(index, &id)| (id, index))
        .collect::<BTreeMap<_, _>>();
    let mut pending = BTreeMap::<Id, Shape>::new();
    let mut dedup = BTreeMap::<NatOp, usize>::new();
    let mut stack = vec![(root, false)];
    while let Some((id, ready)) = stack.pop() {
        k.spend(1)?;
        if slots.contains_key(&id) {
            continue;
        }
        if ready {
            let op = pending
                .remove(&id)
                .expect("planned Nat node missing")
                .op(&slots);
            let slot = if let Some(&old) = dedup.get(&op) {
                old
            } else {
                let next = ops.len();
                dedup.insert(op.clone(), next);
                ops.push(op);
                next
            };
            slots.insert(id, slot);
        } else {
            let Some(node) = shape(k, id)? else {
                return Ok(None);
            };
            let children = node.children();
            if children.contains(&id) {
                return Ok(None);
            }
            pending.insert(id, node);
            stack.push((id, true));
            for child in children.into_iter().rev() {
                if !slots.contains_key(&child) {
                    stack.push((child, false));
                }
            }
        }
    }
    let mut result = slots[&root];
    if matches!(ops[result], NatOp::Choice(..)) {
        ops.push(NatOp::Linear {
            left: result,
            scale: 1,
            right: None,
            offset: 0,
        });
        result = ops.len() - 1;
    }
    Ok(Some(NatPlan { ops, result }))
}

impl NatPlan {
    fn operand(&self, slot: usize, name: &str) -> (String, String) {
        match &self.ops[slot] {
            NatOp::Input(0) => ("%a".into(), "%a_len".into()),
            NatOp::Input(1) => ("%b".into(), "%b_len".into()),
            NatOp::Input(_) => unreachable!("Nat export has at most two arguments"),
            NatOp::Constant(bytes) if bytes.is_empty() => ("null".into(), "0".into()),
            NatOp::Constant(bytes) => {
                (format!("@{name}.nat_const_{slot}"), bytes.len().to_string())
            }
            _ => (format!("%slot{slot}_ptr"), format!("%slot{slot}_len")),
        }
    }

    fn helper(&self, slot: usize, name: &str, size: &str, wide: &str, shift: u32) -> String {
        let middle = match self.ops[slot] {
            NatOp::Linear {
                scale,
                right,
                offset,
                ..
            } => nat2_affine_middle(size, scale, u32::from(right.is_some()), offset),
            NatOp::Product(..) => nat2_product_middle(size),
            NatOp::Subtract(..) => nat2_subtraction_middle(size, false),
            _ => unreachable!("only computed slots have helpers"),
        };
        let middle = middle.replace("ret i32 2", &format!("ret {wide} 2"));
        format!(
            "define internal {wide} @{name}.nat_op_{slot}(ptr %a, {size} %a_len, ptr %b, {size} %b_len, ptr %scratch, {size} %scratch_cap) #0 {{\nentry:\n  br label %start\n{middle}\n  %wide_length = zext {size} %index to {wide}\n  %packed_length = shl {wide} %wide_length, {shift}\n  ret {wide} %packed_length\n}}\n"
        )
    }

    // shortcut: retain every computed slot until return; add liveness reuse when large plans need less scratch.
    pub(super) fn ir(&self, name: &str, arity: usize, target: Target) -> Result<String> {
        // DECISION(2026-12-27): Cap Windows Nat plans at 64 computed operations. Why: larger generated frames can call unresolved __chkstk.
        // shortcut: keep a 64-operation Windows limit; lift it when the backend emits a self-contained stack probe.
        if target == Target::WindowsX86_64
            && self
                .ops
                .iter()
                .filter(|op| {
                    matches!(
                        op,
                        NatOp::Linear { .. }
                            | NatOp::Product(..)
                            | NatOp::Subtract(..)
                            | NatOp::Choice(..)
                    )
                })
                .count()
                > 64
        {
            return Err(Diagnostic::unsupported(
                "buffered Nat Windows plan exceeds 64 computed operations",
            ));
        }
        let size = count_type(target);
        // DECISION(2026-12-26): Pack helper status and full length into one integer. Why: a struct return makes bare Wasm objects require an external stack pointer.
        let (wide, shift) = if target == Target::Wasm32 {
            ("i64", 32)
        } else {
            ("i128", 64)
        };
        let mut ir = String::new();
        for (slot, op) in self.ops.iter().enumerate() {
            match op {
                NatOp::Constant(bytes) if !bytes.is_empty() => {
                    if target == Target::Wasm32 && u32::try_from(bytes.len()).is_err() {
                        return Err(Diagnostic::unsupported(
                            "buffered Nat constant exceeds target size_t",
                        ));
                    }
                    write!(
                        ir,
                        "@{name}.nat_const_{slot} = private unnamed_addr constant [{} x i8] c\"",
                        bytes.len()
                    )
                    .unwrap();
                    for byte in bytes {
                        write!(ir, "\\{byte:02X}").unwrap();
                    }
                    ir.push_str("\"\n");
                }
                NatOp::Linear { .. } | NatOp::Product(..) | NatOp::Subtract(..) => {
                    ir.push_str(&self.helper(slot, name, size, wide, shift));
                }
                _ => {}
            }
        }
        let second = if arity == 2 {
            format!("ptr %b, {size} %b_len, ")
        } else {
            String::new()
        };
        writeln!(
            ir,
            "define i32 @{name}(ptr %a, {size} %a_len, {second}ptr %output, {size} %output_cap, ptr %output_len, ptr %scratch, {size} %scratch_cap) #0 {{\nentry:\n  br label %validate_a"
        )
        .unwrap();
        for (index, input) in ["a", "b"].into_iter().take(arity).enumerate() {
            let next = if index + 1 == arity {
                "plan_start"
            } else {
                "validate_b"
            };
            write!(
                ir,
                "validate_{input}:\n  %{input}_nonempty = icmp ne {size} %{input}_len, 0\n  br i1 %{input}_nonempty, label %check_{input}, label %{next}\ncheck_{input}:\n  %{input}_last_index = sub {size} %{input}_len, 1\n  %{input}_last_ptr = getelementptr i8, ptr %{input}, {size} %{input}_last_index\n  %{input}_last = load i8, ptr %{input}_last_ptr, align 1\n  %{input}_bad = icmp eq i8 %{input}_last, 0\n  br i1 %{input}_bad, label %invalid, label %{next}\n"
            )
            .unwrap();
        }
        ir.push_str("invalid:\n  ret i32 1\nexhausted:\n  ret i32 2\nplan_start:\n");
        let mut top = "0".to_string();
        // DECISION(2026-12-27): Compute both total Nat arms before selecting. Why: one post-order scratch plan keeps validation and exhaustion behavior uniform.
        for (slot, op) in self.ops.iter().enumerate() {
            if let NatOp::Choice(subject, zero, successor) = op {
                let (_, subject_len) = self.operand(*subject, name);
                let (zero_ptr, zero_len) = self.operand(*zero, name);
                let (successor_ptr, successor_len) = self.operand(*successor, name);
                write!(
                    ir,
                    "  %slot{slot}_is_zero = icmp eq {size} {subject_len}, 0\n  %slot{slot}_ptr = select i1 %slot{slot}_is_zero, ptr {zero_ptr}, ptr {successor_ptr}\n  %slot{slot}_len = select i1 %slot{slot}_is_zero, {size} {zero_len}, {size} {successor_len}\n"
                )
                .unwrap();
                continue;
            }
            let (left, right) = match op {
                NatOp::Linear { left, right, .. } => (*left, *right),
                NatOp::Product(a, b) | NatOp::Subtract(a, b) => (*a, Some(*b)),
                _ => continue,
            };
            let (left_ptr, left_len) = self.operand(left, name);
            let (right_ptr, right_len) = right
                .map(|r| self.operand(r, name))
                .unwrap_or_else(|| ("null".into(), "0".into()));
            write!(
                ir,
                "  %slot{slot}_ptr = getelementptr i8, ptr %scratch, {size} {top}\n  %slot{slot}_cap = sub {size} %scratch_cap, {top}\n  %slot{slot}_result = call {wide} @{name}.nat_op_{slot}(ptr {left_ptr}, {size} {left_len}, ptr {right_ptr}, {size} {right_len}, ptr %slot{slot}_ptr, {size} %slot{slot}_cap)\n  %slot{slot}_status = trunc {wide} %slot{slot}_result to i32\n  %slot{slot}_wide_len = lshr {wide} %slot{slot}_result, {shift}\n  %slot{slot}_len = trunc {wide} %slot{slot}_wide_len to {size}\n  %slot{slot}_failed = icmp ne i32 %slot{slot}_status, 0\n  br i1 %slot{slot}_failed, label %exhausted, label %slot{slot}_ok\nslot{slot}_ok:\n  %top{slot} = add {size} {top}, %slot{slot}_len\n"
            )
            .unwrap();
            top = format!("%top{slot}");
        }
        let (result_ptr, result_len) = self.operand(self.result, name);
        write!(
            ir,
            "  %fits = icmp ule {size} {result_len}, %output_cap\n  br i1 %fits, label %copy_start, label %short_output\nshort_output:\n  store {size} {result_len}, ptr %output_len, align 1\n  ret i32 3\ncopy_start:\n  br label %copy\ncopy:\n  %copy_index = phi {size} [ 0, %copy_start ], [ %copy_next, %copy_byte ]\n  %copy_more = icmp ult {size} %copy_index, {result_len}\n  br i1 %copy_more, label %copy_byte, label %done\ncopy_byte:\n  %copy_src = getelementptr i8, ptr {result_ptr}, {size} %copy_index\n  %copy_value = load i8, ptr %copy_src, align 1\n  %copy_dst = getelementptr i8, ptr %output, {size} %copy_index\n  store i8 %copy_value, ptr %copy_dst, align 1\n  %copy_next = add {size} %copy_index, 1\n  br label %copy\ndone:\n  store {size} {result_len}, ptr %output_len, align 1\n  ret i32 0\n}}\nattributes #0 = {{ \"no-builtins\" }}\n"
        )
        .unwrap();
        Ok(ir)
    }
}
