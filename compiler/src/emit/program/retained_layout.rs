// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;
use crate::kernel::{BOOL, FLOAT32, FLOAT64, UNIT_TYPE};

#[derive(Clone, Debug)]
pub(super) enum Layout {
    Scalar,
    Nat,
    Row(Vec<(usize, usize)>),
    Family(Vec<Vec<usize>>),
}

#[derive(Clone, Debug)]
pub(super) struct Layouts {
    pub(super) root: usize,
    pub(super) nodes: Vec<Layout>,
}

struct Builder<'a> {
    kernel: &'a mut Kernel,
    keys: &'a BTreeMap<Symbol, usize>,
    nodes: Vec<Layout>,
    rows: BTreeMap<Id, usize>,
    families: Vec<(Id, Vec<Id>, usize)>,
    edges: usize,
}

impl Layouts {
    pub(super) fn for_type(
        kernel: &mut Kernel,
        ty: Id,
        keys: &BTreeMap<Symbol, usize>,
    ) -> Result<Option<Self>> {
        let mut builder = Builder {
            kernel,
            keys,
            nodes: vec![Layout::Scalar, Layout::Nat],
            rows: BTreeMap::new(),
            families: Vec::new(),
            edges: 0,
        };
        let Some(root) = builder.layout(ty, 0)? else {
            return Ok(None);
        };
        Ok(Some(Self {
            root,
            nodes: builder.nodes,
        }))
    }
}

impl Builder<'_> {
    fn layout(&mut self, ty: Id, depth: usize) -> Result<Option<usize>> {
        // shortcut: complex state types retain the append-only path; raise these bounds after the layout emitter has an incremental budget.
        if depth > 256 || self.nodes.len() >= 4096 || self.edges > 16384 {
            return Ok(None);
        }
        if ty == NAT {
            return Ok(Some(1));
        }
        // Bool.True is the raw word 1, not a heap reference.
        if word_type(ty).is_some() || matches!(ty, BOOL | UNIT_TYPE | FLOAT32 | FLOAT64) {
            return Ok(Some(0));
        }
        if let Node::Row(fields) = self.kernel.get(ty).clone() {
            if let Some(&id) = self.rows.get(&ty) {
                return Ok(Some(id));
            }
            self.edges = self.edges.saturating_add(fields.len());
            if self.edges > 16384 {
                return Ok(None);
            }
            let id = self.nodes.len();
            self.nodes.push(Layout::Scalar);
            self.rows.insert(ty, id);
            let mut row = Vec::with_capacity(fields.len());
            for field in fields {
                if !self.kernel.free_variables(field.ty)?.is_empty() {
                    return Ok(None);
                }
                let Some(&key) = self.keys.get(&field.name) else {
                    return Ok(None);
                };
                let Some(layout) = self.layout(field.ty, depth + 1)? else {
                    return Ok(None);
                };
                row.push((key, layout));
            }
            self.nodes[id] = Layout::Row(row);
            return Ok(Some(id));
        }
        let (head, parameters) = self.kernel.spine(ty)?;
        let Node::Family(def) = self.kernel.get(head) else {
            return Ok(None);
        };
        let def = def.clone();
        if parameters.len() != def.parameters {
            return Ok(None);
        }
        self.edges = self.edges.saturating_add(def.constructors.len());
        if self.edges > 16384 {
            return Ok(None);
        }
        let mut result = def.head_type;
        for _ in 0..def.parameters {
            let Node::Pi { result: next, .. } = *self.kernel.get(result) else {
                return Ok(None);
            };
            result = next;
        }
        if !matches!(self.kernel.get(result), Node::Sort(_)) {
            return Ok(None);
        }
        for (cached_head, cached_parameters, id) in &self.families {
            if *cached_head == head
                && cached_parameters.len() == parameters.len()
                && cached_parameters
                    .iter()
                    .zip(&parameters)
                    .all(|(&a, &b)| a == b)
            {
                return Ok(Some(*id));
            }
        }
        for (cached_head, cached_parameters, id) in &self.families {
            if *cached_head != head || cached_parameters.len() != parameters.len() {
                continue;
            }
            let mut equal = true;
            for (&a, &b) in cached_parameters.iter().zip(&parameters) {
                if !self.kernel.equal(a, b, 0)? {
                    equal = false;
                    break;
                }
            }
            if equal {
                return Ok(Some(*id));
            }
        }
        let id = self.nodes.len();
        self.nodes.push(Layout::Scalar);
        self.families.push((head, parameters.clone(), id));
        let mut constructors = Vec::with_capacity(def.constructors.len());
        for index in 0..def.constructors.len() {
            let mut ty = self.kernel.constructor(head, index, &parameters)?.ty;
            let mut fields = Vec::new();
            while let Node::Pi { domain, result, .. } = *self.kernel.get(ty) {
                self.edges = self.edges.saturating_add(1);
                if self.edges > 16384 {
                    return Ok(None);
                }
                if !self.kernel.free_variables(domain)?.is_empty() {
                    return Ok(None);
                }
                let Some(layout) = self.layout(domain, depth + 1)? else {
                    return Ok(None);
                };
                fields.push(layout);
                ty = result;
            }
            let (result_head, result_parameters) = self.kernel.spine(ty)?;
            if result_head != head || result_parameters.len() != parameters.len() {
                return Ok(None);
            }
            for (&a, &b) in result_parameters.iter().zip(&parameters) {
                if !self.kernel.equal(a, b, 0)? {
                    return Ok(None);
                }
            }
            constructors.push(fields);
        }
        self.nodes[id] = Layout::Family(constructors);
        Ok(Some(id))
    }
}

pub(super) fn emit_compactor(ir: &mut String, layouts: &Layouts) {
    use core::fmt::Write;

    // DECISION(2027-01-02): Copy only checked first-order state at commit. Why: temporary evaluator cells should not accumulate across retained calls. Rejected: tracing untyped words (raw values and references overlap).
    ir.push_str(
        r"define internal i64 @sigmal.program.compact.size(i64 %layout, i64 %header) #0 {
entry:
  switch i64 %layout, label %bad [
",
    );
    for (id, _) in layouts.nodes.iter().enumerate().skip(1) {
        writeln!(ir, "    i64 {id}, label %size{id}").unwrap();
    }
    ir.push_str("  ]\nbad:\n  ret i64 0\n");
    for (id, layout) in layouts.nodes.iter().enumerate().skip(1) {
        match layout {
            Layout::Scalar => unreachable!(),
            Layout::Nat => {
                writeln!(
                    ir,
                    "size{id}:\n  %nat_size = add i64 %header, 1\n  ret i64 %nat_size"
                )
                .unwrap();
            }
            Layout::Row(_) => {
                writeln!(ir, "size{id}:\n  ret i64 3").unwrap();
            }
            Layout::Family(constructors) => {
                writeln!(ir, "size{id}:\n  switch i64 %header, label %bad [").unwrap();
                for (rank, _) in constructors.iter().enumerate() {
                    writeln!(ir, "    i64 {rank}, label %size{id}_case{rank}").unwrap();
                }
                ir.push_str("  ]\n");
                for (rank, fields) in constructors.iter().enumerate() {
                    writeln!(ir, "size{id}_case{rank}:\n  ret i64 {}", fields.len() + 1).unwrap();
                }
            }
        }
    }
    ir.push_str("}\n");

    ir.push_str(
        r"define internal i64 @sigmal.program.compact.copy(ptr %scratch, i64 %old, i64 %layout, i64 %old_end) #0 {
entry:
  %scalar = icmp eq i64 %layout, 0
  %immediate = icmp sle i64 %old, 0
  %skip = or i1 %scalar, %immediate
  br i1 %skip, label %raw, label %check
raw:
  ret i64 %old
check:
  %base = sub i64 %old, 1
  %low = icmp uge i64 %old, 9
  %high = icmp ult i64 %base, %old_end
  %in_heap = and i1 %low, %high
  br i1 %in_heap, label %read, label %full
read:
  %old_ptr = getelementptr i64, ptr %scratch, i64 %base
  %header = load i64, ptr %old_ptr, align 1
  %forwarded = icmp slt i64 %header, 0
  br i1 %forwarded, label %seen, label %measure
seen:
  %seen_ref = sub i64 0, %header
  %seen_offset = sub i64 %seen_ref, %old_end
  %seen_compact = add i64 %seen_offset, 8
  ret i64 %seen_compact
measure:
  %words = call i64 @sigmal.program.compact.size(i64 %layout, i64 %header)
  %remaining = sub i64 %old_end, %base
  %nonempty = icmp ne i64 %words, 0
  %within = icmp ule i64 %words, %remaining
  %valid = and i1 %nonempty, %within
  br i1 %valid, label %allocate, label %full
allocate:
  %new = call i64 @sigmal.program.alloc(ptr %scratch, i64 %words)
  %allocated = icmp ne i64 %new, 0
  br i1 %allocated, label %queue, label %full
queue:
  %queued = call i1 @sigmal.program.push(ptr %scratch, i64 %old, i64 %new, i64 %layout, i64 %header, i64 4)
  br i1 %queued, label %copy_start, label %full
copy_start:
  %new_base = sub i64 %new, 1
  br label %copy_loop
copy_loop:
  %i = phi i64 [ 0, %copy_start ], [ %next, %copy_word ]
  %done = icmp eq i64 %i, %words
  br i1 %done, label %mark, label %copy_word
copy_word:
  %source_index = add i64 %base, %i
  %target_index = add i64 %new_base, %i
  %source_ptr = getelementptr i64, ptr %scratch, i64 %source_index
  %target_ptr = getelementptr i64, ptr %scratch, i64 %target_index
  %word = load i64, ptr %source_ptr, align 1
  store i64 %word, ptr %target_ptr, align 1
  %next = add i64 %i, 1
  br label %copy_loop
mark:
  %forward = sub i64 0, %new
  store i64 %forward, ptr %old_ptr, align 1
  %offset = sub i64 %new, %old_end
  %compact = add i64 %offset, 8
  ret i64 %compact
full:
  ret i64 0
}
",
    );

    ir.push_str(
        r"define internal i1 @sigmal.program.compact.visit(ptr %scratch, i64 %new, i64 %layout, i64 %old_end) #0 {
entry:
  switch i64 %layout, label %bad [
",
    );
    for (id, _) in layouts.nodes.iter().enumerate().skip(1) {
        writeln!(ir, "    i64 {id}, label %visit{id}").unwrap();
    }
    ir.push_str("  ]\nbad:\n  ret i1 false\n");
    for (id, layout) in layouts.nodes.iter().enumerate().skip(1) {
        match layout {
            Layout::Scalar => unreachable!(),
            Layout::Nat => {
                writeln!(ir, "visit{id}:\n  ret i1 true").unwrap();
            }
            Layout::Row(fields) => {
                writeln!(ir, "visit{id}:\n  %row{id}_base = sub i64 %new, 1\n  %row{id}_head_ptr = getelementptr i64, ptr %scratch, i64 %row{id}_base\n  %row{id}_key = load i64, ptr %row{id}_head_ptr, align 1\n  switch i64 %row{id}_key, label %bad [").unwrap();
                for (index, (key, _)) in fields.iter().enumerate() {
                    writeln!(ir, "    i64 {key}, label %row{id}_key{index}").unwrap();
                }
                ir.push_str("  ]\n");
                for index in 0..fields.len() {
                    writeln!(ir, "row{id}_key{index}:\n  br label %row{id}_value").unwrap();
                }
                if fields.is_empty() {
                    continue;
                }
                writeln!(
                    ir,
                    "row{id}_value:\n  %row{id}_layout = phi i64 [ {}, %row{id}_key0 ]",
                    fields[0].1
                )
                .unwrap();
                // A phi's incoming edges must be printed before the next instruction.
                let insert = ir.rfind('\n').unwrap();
                ir.truncate(insert);
                for (index, (_, child)) in fields.iter().enumerate().skip(1) {
                    write!(ir, ", [ {child}, %row{id}_key{index} ]").unwrap();
                }
                ir.push('\n');
                emit_child(
                    ir,
                    &format!("row{id}_value"),
                    0,
                    &format!("%row{id}_layout"),
                );
                emit_child(ir, &format!("row{id}_tail"), 1, &id.to_string());
                ir.push_str("  ret i1 true\n");
            }
            Layout::Family(constructors) => {
                writeln!(ir, "visit{id}:\n  %family{id}_base = sub i64 %new, 1\n  %family{id}_head_ptr = getelementptr i64, ptr %scratch, i64 %family{id}_base\n  %family{id}_rank = load i64, ptr %family{id}_head_ptr, align 1\n  switch i64 %family{id}_rank, label %bad [").unwrap();
                for (rank, _) in constructors.iter().enumerate() {
                    writeln!(ir, "    i64 {rank}, label %family{id}_case{rank}").unwrap();
                }
                ir.push_str("  ]\n");
                for (rank, fields) in constructors.iter().enumerate() {
                    writeln!(ir, "family{id}_case{rank}:").unwrap();
                    for (index, child) in fields.iter().enumerate() {
                        if *child != 0 {
                            emit_child(
                                ir,
                                &format!("family{id}_case{rank}_field{index}"),
                                index,
                                &child.to_string(),
                            );
                        }
                    }
                    ir.push_str("  ret i1 true\n");
                }
            }
        }
    }
    ir.push_str("}\n");

    writeln!(ir, "define internal i1 @sigmal.program.compact(ptr %scratch, i64 %root, i64 %old_end, i64 %top) #0 {{
entry:
  %heap_slot = getelementptr i64, ptr %scratch, i64 0
  %sp_slot = getelementptr i64, ptr %scratch, i64 1
  %value_slot = getelementptr i64, ptr %scratch, i64 4
  store i64 %top, ptr %sp_slot, align 1
  %new_root = call i64 @sigmal.program.compact.copy(ptr %scratch, i64 %root, i64 {}, i64 %old_end)
  %root_ref = icmp sgt i64 %root, 0
  %root_missing = icmp eq i64 %new_root, 0
  %root_failed = and i1 %root_ref, %root_missing
  br i1 %root_failed, label %failed, label %root_ready
root_ready:
  store i64 %new_root, ptr %value_slot, align 1
  br label %visit_loop
visit_loop:
  %cursor = phi i64 [ %top, %root_ready ], [ %next_cursor, %visited ]
  %sp = load i64, ptr %sp_slot, align 1
  %pending = icmp ugt i64 %cursor, %sp
  br i1 %pending, label %visit_entry, label %slide_start
visit_entry:
  %next_cursor = sub i64 %cursor, 4
  %new_index = add i64 %next_cursor, 1
  %layout_index = add i64 %next_cursor, 2
  %new_ptr = getelementptr i64, ptr %scratch, i64 %new_index
  %layout_ptr = getelementptr i64, ptr %scratch, i64 %layout_index
  %new = load i64, ptr %new_ptr, align 1
  %layout = load i64, ptr %layout_ptr, align 1
  %visit_ok = call i1 @sigmal.program.compact.visit(ptr %scratch, i64 %new, i64 %layout, i64 %old_end)
  br i1 %visit_ok, label %visited, label %failed
visited:
  br label %visit_loop
slide_start:
  %copy_end = load i64, ptr %heap_slot, align 1
  %copy_words = sub i64 %copy_end, %old_end
  br label %slide_loop
slide_loop:
  %slide_i = phi i64 [ 0, %slide_start ], [ %slide_next, %slide_word ]
  %slide_done = icmp eq i64 %slide_i, %copy_words
  br i1 %slide_done, label %success, label %slide_word
slide_word:
  %source_index = add i64 %old_end, %slide_i
  %target_index = add i64 8, %slide_i
  %source_ptr = getelementptr i64, ptr %scratch, i64 %source_index
  %target_ptr = getelementptr i64, ptr %scratch, i64 %target_index
  %word = load i64, ptr %source_ptr, align 1
  store i64 %word, ptr %target_ptr, align 1
  %slide_next = add i64 %slide_i, 1
  br label %slide_loop
success:
  %compact_end = add i64 %copy_words, 8
  store i64 %compact_end, ptr %heap_slot, align 1
  store i64 %top, ptr %sp_slot, align 1
  ret i1 true
failed:
  br label %restore_loop
restore_loop:
  %restore_cursor = phi i64 [ %top, %failed ], [ %restore_next, %restore_word ]
  %restore_sp = load i64, ptr %sp_slot, align 1
  %restore_pending = icmp ugt i64 %restore_cursor, %restore_sp
  br i1 %restore_pending, label %restore_word, label %restored
restore_word:
  %restore_next = sub i64 %restore_cursor, 4
  %restore_old_index = add i64 %restore_next, 0
  %restore_head_index = add i64 %restore_next, 3
  %restore_old_ptr = getelementptr i64, ptr %scratch, i64 %restore_old_index
  %restore_head_ptr = getelementptr i64, ptr %scratch, i64 %restore_head_index
  %restore_old = load i64, ptr %restore_old_ptr, align 1
  %restore_head = load i64, ptr %restore_head_ptr, align 1
  %restore_base = sub i64 %restore_old, 1
  %restore_target = getelementptr i64, ptr %scratch, i64 %restore_base
  store i64 %restore_head, ptr %restore_target, align 1
  br label %restore_loop
restored:
  store i64 %old_end, ptr %heap_slot, align 1
  store i64 %top, ptr %sp_slot, align 1
  ret i1 false
}}", layouts.root).unwrap();
}

fn emit_child(ir: &mut String, label: &str, offset: usize, layout: &str) {
    use core::fmt::Write;
    writeln!(ir, "  %{label}_index = add i64 %new, {offset}\n  %{label}_ptr = getelementptr i64, ptr %scratch, i64 %{label}_index\n  %{label}_old = load i64, ptr %{label}_ptr, align 1\n  %{label}_copy = call i64 @sigmal.program.compact.copy(ptr %scratch, i64 %{label}_old, i64 {layout}, i64 %old_end)\n  %{label}_ref = icmp sgt i64 %{label}_old, 0\n  %{label}_missing = icmp eq i64 %{label}_copy, 0\n  %{label}_failed = and i1 %{label}_ref, %{label}_missing\n  br i1 %{label}_failed, label %bad, label %{label}_ready\n{label}_ready:\n  store i64 %{label}_copy, ptr %{label}_ptr, align 1").unwrap();
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn repeated_nested_rows_share_one_layout_per_type() {
        let mut kernel = Kernel::new(crate::Limits::default()).unwrap();
        let keys = BTreeMap::from([("a".into(), 1), ("b".into(), 2)]);
        let mut ty = NAT;
        for _ in 0..30 {
            let a = kernel.put(Node::Var).unwrap();
            let b = kernel.put(Node::Var).unwrap();
            ty = kernel
                .put(Node::Row(vec![
                    crate::kernel::Field {
                        name: "a".into(),
                        var: a,
                        ty,
                    },
                    crate::kernel::Field {
                        name: "b".into(),
                        var: b,
                        ty,
                    },
                ]))
                .unwrap();
        }
        let layouts = Layouts::for_type(&mut kernel, ty, &keys).unwrap().unwrap();
        assert_eq!(layouts.nodes.len(), 32);
    }
}
