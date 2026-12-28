// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use super::*;

// One tree per constructor field that contributes a hypothesis. Keep
// single-field records here: the path to a child still needs every key.
pub enum Children {
    Leaf(Item),
    Function(Id, Id, Box<Children>),
    Record(Vec<(Symbol, Children)>),
}

impl Children {
    // Follow exactly the child paths that reduction will use. If a record
    // supplies only one recursive answer the arm receives that answer directly.
    pub fn hypothesis(
        &self,
        k: &mut Kernel,
        leaf: &impl Fn(&mut Kernel, Item, usize) -> Result<Id>,
        d: usize,
    ) -> Result<Id> {
        k.step(d)?;
        match self {
            Children::Leaf(child) => leaf(k, *child, d),
            Children::Function(var, domain, body) => {
                let result = body.hypothesis(k, leaf, d + 1)?;
                k.put(Node::Pi {
                    var: *var,
                    domain: *domain,
                    result,
                })
            }
            Children::Record(fields) => {
                let mut row = Vec::new();
                for (name, tree) in fields {
                    let ty = tree.hypothesis(k, leaf, d + 1)?;
                    row.push(Field {
                        name: name.clone(),
                        var: k.put(Node::Var)?,
                        ty,
                    });
                }
                if let [only] = row.as_slice() {
                    Ok(only.ty)
                } else {
                    k.put(Node::Row(row))
                }
            }
        }
    }

    pub(crate) fn grouped(&self) -> bool {
        match self {
            Children::Leaf(_) => false,
            Children::Function(_, _, child) => child.grouped(),
            Children::Record(fields) => match fields.as_slice() {
                [(_, child)] => child.grouped(),
                _ => true,
            },
        }
    }

    // Express a record of answers using one fresh variable per leaf.
    // Under a function, each variable takes the enclosing arguments:
    // f x = { left = l x, right = r x }.
    pub(crate) fn template(
        &self,
        k: &mut Kernel,
        vars: &mut Vec<Id>,
        args: &mut Vec<Id>,
    ) -> Result<Id> {
        match self {
            Children::Leaf(_) => {
                let slot = k.put(Node::Var)?;
                vars.push(slot);
                k.specialize(slot, args, 0)
            }
            Children::Function(_, _, child) => {
                let var = k.put(Node::Var)?;
                args.push(var);
                let body = child.template(k, vars, args)?;
                args.pop();
                k.put(Node::Lam { var, body })
            }
            Children::Record(fields) => {
                if let [(_, only)] = fields.as_slice() {
                    return only.template(k, vars, args);
                }
                let mut values = Vec::new();
                for (key, child) in fields {
                    values.push((key.clone(), child.template(k, vars, args)?));
                }
                k.put(Node::Record(values))
            }
        }
    }

    // Supply the current children in template order. Their indices and
    // bound arguments can differ at each occurrence of this constructor.
    pub(crate) fn leaves(
        self,
        k: &mut Kernel,
        args: &mut Vec<(Id, Id)>,
        out: &mut Vec<Children>,
    ) -> Result<()> {
        match self {
            Children::Leaf(_) => {
                k.spend(args.len())?;
                let mut tree = self;
                for &(var, domain) in args.iter().rev() {
                    tree = Children::Function(var, domain, Box::new(tree));
                }
                out.push(tree);
            }
            Children::Function(var, domain, child) => {
                args.push((var, domain));
                child.leaves(k, args, out)?;
                args.pop();
            }
            Children::Record(fields) => {
                for (_, child) in fields {
                    child.leaves(k, args, out)?;
                }
            }
        }
        Ok(())
    }
}

impl Kernel {
    // Skip the constructor fields and require S^m of the recursive
    // answer. S^m of a field can have the same type and a different value.
    pub(super) fn fixed_stride(&self, mut step: Id, fields: usize) -> Option<usize> {
        for _ in 0..fields {
            step = self.lambda(step)?.1;
        }
        let (answer, result) = self.lambda(step)?;
        let (base, len) = self.open_successors(result);
        (base == answer && len > 0).then_some(len)
    }

    // Recognize F(0) = seed; F(S k) = S^stride (F k) without reducing an open input.
    pub(crate) fn fixed_fold(&self, value: Id) -> Option<(Id, Id, u32)> {
        let Node::Cases { subject, elim } = self.get(value) else {
            return None;
        };
        if elim.family != NAT || !elim.recursive {
            return None;
        }
        let seed = *elim.arms.get(NAT_ZERO)?;
        let stride = self.fixed_stride(*elim.arms.get(NAT_SUCCESSOR)?, 1)?;
        Some((*subject, seed, stride.try_into().ok()?))
    }

    // A checked fold can return a function whose one argument passes unchanged
    // to the recursive answer. Its zero arm remains a function until called.
    pub(crate) fn carried_successor_fold(&self, value: Id) -> Option<(Id, Id, u32)> {
        let Node::Cases { subject, elim } = self.get(value) else {
            return None;
        };
        if elim.family != NAT || !elim.recursive {
            return None;
        }
        let (_, step) = self.lambda(*elim.arms.get(NAT_SUCCESSOR)?)?;
        let (answer, step) = self.lambda(step)?;
        let (arg, body) = self.lambda(step)?;
        let (base, len) = self.open_successors(body);
        (len > 0 && matches!(self.get(base), Node::App(f, x) if *f == answer && *x == arg))
            .then_some((*subject, *elim.arms.get(NAT_ZERO)?, len.try_into().ok()?))
    }

    // DECISION(2026-12-26): Recognize only the checked standard Nat predecessor equation. Why: arbitrary-width byte subtraction must preserve zero and the constructor field exactly.
    pub(crate) fn plain_predecessor(&self, value: Id, input: Id) -> bool {
        let Node::Cases { subject, elim } = self.get(value) else {
            return false;
        };
        *subject == input
            && elim.family == NAT
            && !elim.recursive
            && elim.arms.len() == 2
            && elim.arms[NAT_ZERO] == ZERO
            && matches!(self.lambda(elim.arms[NAT_SUCCESSOR]), Some((var, body)) if var == body)
    }

    pub(crate) fn split_nat_match(&mut self, value: Id) -> Result<Option<(Id, Id, Id)>> {
        let Node::Cases { subject, elim } = self.get(value) else {
            return Ok(None);
        };
        if elim.family != NAT || elim.recursive || elim.arms.len() != 2 {
            return Ok(None);
        }
        let subject = *subject;
        let mut elim = elim.clone();
        let zero = self.force_arm(elim.arms[NAT_ZERO], 0)?;
        let successor = self.force_arm(elim.arms[NAT_SUCCESSOR], 0)?;
        let Some((var, body)) = self.lambda(successor) else {
            return Ok(None);
        };
        elim.arms[NAT_ZERO] = ZERO;
        elim.arms[NAT_SUCCESSOR] = self.put(Node::Lam { var, body: var })?;
        let predecessor = self.put(Node::Cases { subject, elim })?;
        Ok(Some((
            subject,
            zero,
            self.replace(body, var, predecessor, 0)?,
        )))
    }

    // DECISION(2026-12-26): Extract a checked product only when its addend is independent of both step binders. Why: an addend using the predecessor can make a triangular number instead of a product.
    pub(crate) fn product_parts(&self, value: Id) -> Option<(Id, Id)> {
        let Node::Cases { subject, elim } = self.get(value) else {
            return None;
        };
        if elim.family != NAT || !elim.recursive {
            return None;
        }
        if elim.arms.get(NAT_ZERO) != Some(&ZERO) {
            return None;
        }
        let (predecessor, step) = elim
            .arms
            .get(NAT_SUCCESSOR)
            .and_then(|&arm| self.lambda(arm))?;
        let (answer, body) = self.lambda(step)?;
        let Some((fold_subject, seed, 1)) = self.fixed_fold(body) else {
            return None;
        };
        let addend = if fold_subject == answer {
            seed
        } else if seed == answer {
            fold_subject
        } else {
            return None;
        };
        (self.unaffected(addend, predecessor) && self.unaffected(addend, answer))
            .then_some((addend, *subject))
    }

    pub(crate) fn product_fold(&self, value: Id, a: Id, b: Id) -> bool {
        self.product_parts(value) == Some((a, b))
    }

    // DECISION(2026-12-26): Extract only the checked saturating subtraction equation. Why: its byte loop must preserve zero and decrement the recursive answer exactly once per step.
    pub(crate) fn subtraction_parts(&self, value: Id) -> Option<(Id, Id)> {
        let Node::Cases { subject, elim } = self.get(value) else {
            return None;
        };
        if elim.family != NAT || !elim.recursive || elim.arms.len() != 2 {
            return None;
        }
        let (predecessor, step) = self.lambda(elim.arms[NAT_SUCCESSOR])?;
        let (answer, body) = self.lambda(step)?;
        let initial = elim.arms[NAT_ZERO];
        (self.plain_predecessor(body, answer)
            && self.unaffected(initial, predecessor)
            && self.unaffected(initial, answer))
        .then_some((initial, *subject))
    }

    pub(crate) fn subtraction_fold(&self, value: Id, a: Id, b: Id) -> bool {
        self.subtraction_parts(value) == Some((a, b))
    }

    // mask (S k) = S (twice (mask k)). The inner fold must double
    // the previous answer, even when the predecessor k has the same type.
    fn mask_step(&self, step: Id) -> bool {
        let Some((answer, result)) = self.lambda(step).and_then(|(_, f)| self.lambda(f)) else {
            return false;
        };
        let (twice, 1) = self.open_successors(result) else {
            return false;
        };
        let Node::Cases { subject, elim } = self.get(twice) else {
            return false;
        };
        *subject == answer
            && elim.recursive
            && elim.family == NAT
            && elim.arms.get(NAT_ZERO) == Some(&ZERO)
            && elim
                .arms
                .get(NAT_SUCCESSOR)
                .is_some_and(|&s| self.fixed_stride(s, 1) == Some(2))
    }

    // Specialize only an explicit arm. Replay may supply a neutral branch,
    // in which case all answers must still be passed in their original shape.
    fn split_arm(
        &mut self,
        mut body: Id,
        arity: usize,
        children: &[(Id, Children)],
        depth: usize,
    ) -> Result<Option<Id>> {
        let mut binders = Vec::new();
        for _ in 0..arity {
            self.step(depth)?;
            let Some((var, next)) = self.lambda(body) else {
                return Ok(None);
            };
            binders.push(var);
            body = next;
        }
        let mut map = BTreeMap::new();
        for (_, child) in children {
            self.step(depth)?;
            let Some((var, next)) = self.lambda(body) else {
                return Ok(None);
            };
            if child.grouped() {
                map.insert(var, child.template(self, &mut binders, &mut Vec::new())?);
            } else {
                binders.push(var);
            }
            body = next;
        }
        body = self.rewrite(body, &map, depth)?;
        // Splitting offers no saving when the arm uses every answer.
        self.spend(binders.len() - arity)?;
        if binders[arity..]
            .iter()
            .all(|&var| !self.unaffected(body, var))
        {
            return Ok(None);
        }
        for var in binders.into_iter().rev() {
            body = self.put(Node::Lam { var, body })?;
        }
        Ok(Some(body))
    }

    // An optimized match binds only the constructor fields. The core
    // eliminator also binds one unused answer per recursive field, before
    // any lambdas belonging to the result. Classify fields on the original
    // positive signature, just as in children().
    pub fn explicit_arm(&mut self, head: Id, index: usize, arm: Id) -> Result<Id> {
        let def = self.family(head)?;
        let (binder, parameters) = (def.self_var, def.parameters);
        let mut signature = def.constructors[index].1;
        let mut arity = 0;
        let mut answers = 0;
        while let Node::Pi { domain, result, .. } = *self.get(signature) {
            self.step(0)?;
            if arity >= parameters && self.mentions(domain, binder)? {
                answers += 1;
            }
            arity += 1;
            signature = result;
        }
        if answers == 0 {
            return Ok(arm);
        }
        let mut fields = Vec::new();
        let mut body = arm;
        for _ in parameters..arity {
            let Node::Lam { var, body: next } = *self.get(body) else {
                return Err(Diagnostic::new(0..0, "match arm lacks a field binder"));
            };
            fields.push(var);
            body = next;
        }
        for _ in 0..answers {
            let var = self.put(Node::Var)?;
            body = self.put(Node::Lam { var, body })?;
        }
        for var in fields.into_iter().rev() {
            body = self.put(Node::Lam { var, body })?;
        }
        Ok(body)
    }

    // Classify children in the declaration, before substitution can make an
    // ordinary field's type look like the family being eliminated.
    pub fn children(
        &mut self,
        instance: Id,
        index: usize,
        fields: &[Id],
        depth: usize,
    ) -> Result<Vec<(Id, Children)>> {
        let (head, args) = self.spine(instance)?;
        let def = self.family(head)?;
        let (binder, parameters) = (def.self_var, def.parameters);
        let mut signature = def.constructors[index].1;
        let mut children = Vec::new();
        let mut map = BTreeMap::from([(binder, head)]);
        // Track actual arguments in telescope order. A recursive field may
        // have different indices from the parent, even in a neutral result.
        for (position, &value) in args[..parameters].iter().chain(fields).enumerate() {
            self.step(depth)?;
            let Node::Pi {
                var,
                domain,
                result,
            } = *self.get(signature)
            else {
                return Err(Diagnostic::new(0..0, "invalid constructor arity"));
            };
            if position >= parameters
                && let Some(tree) = self.field_children(binder, domain, value, &map, depth)?
            {
                children.push((value, tree));
            }
            map.insert(var, value);
            signature = result;
        }
        Ok(children)
    }

    // Follow the checked positive shape in the declaration. Instantiate
    // each leaf with actual arguments and earlier field projections.
    fn field_children(
        &mut self,
        binder: Id,
        ty: Id,
        value: Id,
        map: &BTreeMap<Id, Id>,
        depth: usize,
    ) -> Result<Option<Children>> {
        self.step(depth)?;
        if !self.mentions(ty, binder)? {
            return Ok(None);
        }
        let d = depth + 1;
        let tree = match *self.get(ty) {
            Node::Pi {
                var,
                domain,
                result,
            } => {
                let arg = self.put(Node::Var)?;
                let child = self.apply(value, arg, d)?;
                let mut inner = map.clone();
                inner.insert(var, arg);
                let Some(body) = self.field_children(binder, result, child, &inner, d)? else {
                    return Ok(None);
                };
                Children::Function(arg, self.rewrite(domain, map, d)?, Box::new(body))
            }
            Node::Row(ref fields) => {
                let mut inner = map.clone();
                let mut children = Vec::new();
                for field in fields.clone() {
                    let name = self.rewrite_symbol(&field.name, map, d)?;
                    let v = self.project(value, &name)?;
                    if let Some(child) = self.field_children(binder, field.ty, v, &inner, d)? {
                        children.push((name, child));
                    }
                    inner.insert(field.var, v);
                }
                if children.is_empty() {
                    return Ok(None);
                }
                Children::Record(children)
            }
            _ => {
                if self.spine(ty)?.0 != binder {
                    return Err(Diagnostic::new(0..0, "expected a positive recursive field"));
                }
                let ty = self.rewrite(ty, map, depth)?;
                Children::Leaf(Item { value, ty })
            }
        };
        Ok(Some(tree))
    }
}

enum Build {
    Arm(Id),
    Lambda(Id),
    Record(Vec<Symbol>),
}

enum Task {
    Visit(Children),
    Unused(Id),
    Save(Item),
    Finish(Build, core::ops::Range<usize>),
}

// Each visit leaves one answer. A constructor arm consumes its fields
// followed by the answers in declaration order. Child indices may change
// at each visit, while the motive and the arms stay the same.
pub(super) struct Reduction {
    elim: Box<Eliminator>,
    work: Vec<Task>,
    values: Vec<Id>,
    // A single reduction fixes the arms and motive. Start caching only
    // after a fork, so a linear fold needs no table of past answers.
    shared: Option<BTreeMap<Id, (Id, Id)>>,
    // Keep the checked arms intact for stuck matches and proof export.
    split: BTreeMap<usize, Option<Id>>,
}

impl Reduction {
    pub(super) fn new(subject: Id, elim: Box<Eliminator>) -> Self {
        let root = Item {
            value: subject,
            ty: elim.family,
        };
        Self {
            elim,
            work: alloc::vec![Task::Visit(Children::Leaf(root))],
            values: Vec::new(),
            shared: None,
            split: BTreeMap::new(),
        }
    }

    // A branch body can expose a second suspended recursor. Let the
    // substitution stack evaluate it and supply its answer before continuing.
    pub(super) fn answer(&mut self, value: Id) {
        self.values.push(value);
    }

    // The final arm already returns the answer for the entire match.
    // Release its work stack before entering another suspended match.
    pub(super) fn continuation(self: Box<Self>) -> Option<Box<Self>> {
        (!self.work.is_empty() || !self.values.is_empty()).then_some(self)
    }

    fn arm(
        &mut self,
        k: &mut Kernel,
        ty: Id,
        index: usize,
        fields: &[Id],
        depth: usize,
    ) -> Result<(Id, Vec<Children>)> {
        let branch = self.elim.arm(index)?;
        let children = k.children(ty, index, fields, depth)?;
        if children.iter().any(|(_, child)| child.grouped()) {
            let prepared = match self.split.get(&index) {
                Some(&saved) => saved,
                None => {
                    let result = k.split_arm(branch, fields.len(), &children, depth)?;
                    self.split.insert(index, result);
                    result
                }
            };
            if let Some(arm) = prepared {
                let mut leaves = Vec::new();
                for (_, child) in children {
                    child.leaves(k, &mut Vec::new(), &mut leaves)?;
                }
                return Ok((arm, leaves));
            }
        }
        Ok((
            branch,
            children.into_iter().map(|(_, child)| child).collect(),
        ))
    }

    // A checked arm takes the constructor fields, then one answer per
    // recursive field. A neutral function might use every remaining input.
    fn schedule_children(
        &mut self,
        k: &mut Kernel,
        branch: Id,
        arity: usize,
        children: Vec<Children>,
    ) -> Result<usize> {
        if children.is_empty() {
            return Ok(0);
        }
        k.spend(arity)?;
        let mut next = k.lambda(branch);
        for _ in 0..arity {
            next = next.and_then(|(_, body)| k.lambda(body));
        }
        let first = self.work.len();
        let mut visits = 0;
        for child in children {
            if let Some((var, body)) = next {
                next = k.lambda(body);
                if !k.mentions(body, var)? {
                    self.work.push(Task::Unused(var));
                    continue;
                }
            }
            visits += 1;
            self.work.push(Task::Visit(child));
        }
        if visits > 1 {
            self.shared.get_or_insert_default();
        }
        self.work[first..].reverse();
        Ok(visits)
    }

    fn closed_nat(&self, k: &mut Kernel, value: Id, n: Nat) -> Result<Option<Id>> {
        let zero = self.elim.arm(NAT_ZERO)?;
        if n == Nat::Small(0) {
            return Ok(Some(zero));
        }
        let step = self.elim.arm(NAT_SUCCESSOR)?;
        let result = if Some(step) == k.distance_step {
            let Node::Natural(start) = k.get(zero) else {
                return Ok(None);
            };
            start.clone().distance(k, &n)?
        } else if let Some(len) = k.fixed_stride(step, 1)
            && let Ok(stride) = u32::try_from(len)
        {
            // F(0) = start, F(S k) = S^stride (F k). The chain must
            // end at the hypothesis. S^stride k has a different value.
            let Node::Natural(start) = k.get(zero) else {
                // At an open base keep every successor for matching, but
                // the unused predecessors of n need no terms or stack.
                let count = n
                    .as_u128()
                    .and_then(|n| usize::try_from(n).ok())
                    .and_then(|n| n.checked_mul(len))
                    .ok_or_else(|| Diagnostic::limit("checking step limit exceeded"))?;
                k.spend(count)?;
                if count > k.max_nodes - k.terms.len() {
                    return Err(Diagnostic::limit("term limit exceeded"));
                }
                let mut value = zero;
                for _ in 0..count {
                    value = k.next(value)?;
                }
                return Ok(Some(value));
            };
            n.advance(k, stride, &start.clone())?
        } else if zero == ZERO && k.mask_step(step) {
            // Starting at zero gives 2^n - 1, the low n bits of -1.
            Nat::Small(0).residue(k, &n, true)?.1
        } else {
            return k.position_fold(zero, step, value);
        };
        k.natural(result).map(Some)
    }

    pub(super) fn advance(&mut self, k: &mut Kernel, depth: usize) -> Result<Evaluation> {
        let mismatch = || Diagnostic::new(0..0, "wrong number of recursive answers");
        while let Some(task) = self.work.pop() {
            k.step(depth)?;
            let start = self.values.len();
            match task {
                Task::Visit(Children::Leaf(item @ Item { value, ty })) => {
                    if let Some(shared) = &self.shared {
                        // Two fields can instantiate Tree A independently.
                        // Require the same family, parameters and indices.
                        if let Some(&(previous, result)) = shared.get(&value)
                            && (previous == ty || k.spine(previous)? == k.spine(ty)?)
                        {
                            self.values.push(result);
                            continue;
                        }
                        // Save only after the whole visit, including a suspended
                        // substitution, has delivered its result.
                        self.work.push(Task::Save(item));
                    }
                    if let Some(result) = k.position_value(&self.elim, value)? {
                        self.values.push(result);
                        continue;
                    }
                    if let Some(result) = k.convert_count(&self.elim, value)? {
                        self.values.push(result);
                        continue;
                    }
                    // Check the cost of visiting every predecessor only if
                    // no shortcut applies and the arm needs its answer.
                    let count = match *k.get(value) {
                        Node::Position { index, .. } => index,
                        _ => value,
                    };
                    let mut limit = None;
                    if let Node::Natural(n) = k.get(count) {
                        let steps = n.as_u128().unwrap_or(u128::MAX);
                        if ty == NAT
                            && let Some(result) = self.closed_nat(k, value, n.clone())?
                        {
                            self.values.push(result);
                            continue;
                        }
                        if steps > k.remaining as u128 {
                            limit = Some("checking step limit exceeded");
                        } else if steps.saturating_sub(1) > (k.max_nodes - k.terms.len()) as u128 {
                            limit = Some("term limit exceeded");
                        }
                    }
                    let Some((index, fields)) = k.select_arm(value, depth)? else {
                        let mut next = self.elim.clone();
                        next.family = ty;
                        self.values.push(k.put(Node::Cases {
                            subject: value,
                            elim: next,
                        })?);
                        continue;
                    };
                    let arity = fields.len();
                    let (branch, children) = self.arm(k, ty, index, &fields, depth + 1)?;
                    self.values.extend(fields);
                    let args = start..self.values.len() + children.len();
                    self.work.push(Task::Finish(Build::Arm(branch), args));
                    let visits = self.schedule_children(k, branch, arity, children)?;
                    if visits > 0
                        && let Some(message) = limit
                    {
                        return Err(Diagnostic::limit(message));
                    }
                }
                // Keep the argument position. The binder is absent from its
                // body, so binding it to itself has no effect.
                Task::Unused(var) => self.values.push(var),
                Task::Save(Item { value, ty }) => {
                    let result = *self.values.last().ok_or_else(mismatch)?;
                    self.shared.as_mut().unwrap().insert(value, (ty, result));
                }
                Task::Visit(Children::Function(var, _, body)) => {
                    self.work
                        .push(Task::Finish(Build::Lambda(var), start..start + 1));
                    self.work.push(Task::Visit(*body));
                }
                Task::Visit(Children::Record(fields)) => {
                    // A single contributing field supplies its answer directly.
                    let (keys, children): (Vec<_>, Vec<_>) = fields.into_iter().unzip();
                    if keys.len() > 1 {
                        self.shared.get_or_insert_default();
                        let args = start..start + keys.len();
                        self.work.push(Task::Finish(Build::Record(keys), args));
                    }
                    self.work
                        .extend(children.into_iter().rev().map(Task::Visit));
                }
                Task::Finish(build, args) => {
                    if self.values.len() != args.end {
                        return Err(mismatch());
                    }
                    let base = args.start;
                    let inputs = &self.values[args];
                    let result = match build {
                        Build::Arm(branch) => {
                            match k.prepare_fields(branch, inputs, &BTreeMap::new(), depth + 1)? {
                                Evaluation::Value(value) => value,
                                body => {
                                    self.values.truncate(base);
                                    return Ok(body);
                                }
                            }
                        }
                        Build::Lambda(var) => k.put(Node::Lam {
                            var,
                            body: inputs[0],
                        })?,
                        Build::Record(keys) => {
                            let fields = keys.into_iter().zip(inputs.iter().copied()).collect();
                            k.put(Node::Record(fields))?
                        }
                    };
                    self.values.truncate(base);
                    self.values.push(result);
                }
            }
        }
        match self.values.as_slice() {
            &[value] => Ok(Evaluation::Value(value)),
            _ => Err(mismatch()),
        }
    }
}
