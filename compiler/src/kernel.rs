// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! Terms and types share the same arena. Each parameter has a unique slot.
//! A function body is checked once with a neutral parameter. Application
//! substitutes an argument into that open normal form and contracts new redexes.
mod bits;
mod children;
mod family;
mod levels;
mod nat;
mod sequences;
mod symbols;
pub use children::Children;
use children::Reduction;
pub use family::{Eliminator, FamilyDef};
pub(crate) use nat::Nat;
pub(crate) use nat::Shared;
pub(crate) use sequences::IndexProfile;
pub use sequences::SequenceProfile;
pub use symbols::{KeyAdapters, SymbolProfile};

use crate::{Diagnostic, Limits, Result, syntax::Literal};
use alloc::boxed::Box;
use alloc::{
    collections::{BTreeMap, BTreeSet},
    string::String,
    vec::Vec,
};

pub type Id = usize;
pub(crate) const NORMALIZATION_DEPTH_LIMIT: usize = 80;

type Substitution = alloc::rc::Rc<BTreeMap<Id, Id>>;
type RewriteMemo = BTreeMap<Id, (Substitution, Id)>;

enum Evaluation {
    Value(Id),
    Body(Id, Substitution),
}

#[derive(Clone, Copy, Debug)]
pub struct Item {
    pub value: Id,
    pub ty: Id,
}

include!("../../book/src/examples/word-operations.rs");

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct WordOp {
    pub kind: Op,
    // Comparisons return Bool, so their result cannot tell us the operand width.
    pub input: Id,
}

#[derive(Clone, Copy)]
pub struct WordType {
    pub id: Id,
    pub name: &'static str,
    pub bits: u32,
    pub signed: bool,
}

pub fn word_type(id: Id) -> Option<WordType> {
    let (name, bits, signed) = match id {
        U8 => ("U8", 8, false),
        U16 => ("U16", 16, false),
        U32 => ("U32", 32, false),
        U64 => ("U64", 64, false),
        I8 => ("I8", 8, true),
        I16 => ("I16", 16, true),
        I32 => ("I32", 32, true),
        I64 => ("I64", 64, true),
        _ => return None,
    };
    Some(WordType {
        id,
        name,
        bits,
        signed,
    })
}

impl WordType {
    pub(crate) fn mask(self) -> u64 {
        u64::MAX >> (64 - self.bits)
    }

    fn wrap(self, bits: u64) -> Node {
        Node::Word(self.id, bits & self.mask())
    }

    fn sign_extend(self, bits: u64) -> i64 {
        let shift = 64 - self.bits;
        ((bits << shift) as i64) >> shift
    }

    // A numeral is nonnegative. A leading minus is an ordinary application.
    pub fn literal_max(self) -> u64 {
        u64::MAX >> (64 - self.bits + u32::from(self.signed))
    }
}

impl WordOp {
    pub fn operands(self) -> WordType {
        word_type(self.input).expect("invalid word type")
    }

    pub fn result(self) -> Id {
        match self.kind {
            Op::Eq | Op::Lt => BOOL,
            _ => self.input,
        }
    }

    // The low bits of a sum, difference or product are independent of
    // signedness. Only order and right shift need the signed interpretation.
    fn eval(self, a: u64, b: u64) -> Node {
        let ty = self.operands();
        let count = b as u32 & (ty.bits - 1);
        let value = match self.kind {
            Op::Eq => return Node::Constructor(BOOL, bool_index(a == b)),
            Op::Lt => {
                let less = if ty.signed {
                    ty.sign_extend(a) < ty.sign_extend(b)
                } else {
                    a < b
                };
                return Node::Constructor(BOOL, bool_index(less));
            }
            Op::Add => a.wrapping_add(b),
            Op::Sub => a.wrapping_sub(b),
            Op::Mul => a.wrapping_mul(b),
            Op::And => a & b,
            Op::Or => a | b,
            Op::Xor => a ^ b,
            Op::Shl => a << count,
            Op::Shr if ty.signed => (ty.sign_extend(a) >> count) as u64,
            Op::Shr => a >> count,
        };
        ty.wrap(value)
    }
}

/// A resolved key contains no variables. Local symbols use the declaring
/// site's arena slot for the lifetime of this checking request.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Symbol {
    Text(String),
    Nat(Nat),
    Bytes(Vec<u8>),
    Local(Id),
    Open(Id),
}

impl core::fmt::Display for Symbol {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Text(s) => write!(f, "{s:?}"),
            Self::Nat(n) => write!(f, "@{{ NatSym {n} }}"),
            Self::Bytes(bytes) => {
                f.write_str("@{ BytesSym b\"")?;
                for byte in bytes {
                    write!(f, "\\x{byte:02x}")?;
                }
                f.write_str("\" }")
            }
            Self::Local(_) => f.write_str("(local symbol)"),
            Self::Open(_) => f.write_str("(open symbol)"),
        }
    }
}

impl From<&str> for Symbol {
    fn from(name: &str) -> Self {
        Self::Text(name.into())
    }
}

#[derive(Clone, Debug)]
pub struct Field {
    pub name: Symbol,
    pub var: Id,
    pub ty: Id,
}

#[derive(Clone, Debug)]
pub enum Node {
    Var,
    // Opaque constants compare by their arena slot, which survives substitution.
    Atom,
    // A rigid variable in the profile context, typed by its declaration.
    Parameter(Id),
    // Positive private counts use the same magnitude as public naturals.
    Count(Nat),
    Literal(Literal),
    Natural(Nat),
    // Both slots hold closed naturals, with index strictly below bound.
    Position { bound: Id, index: Id },
    // The type identifies the carrier. Unused high bits are always zero.
    Word(Id, u64),
    // Source and destination are fixed scalar types.
    Cast(Id, Id),
    Float32(u32),
    Float64(u64),
    Family(Box<FamilyDef>),
    Constructor(Id, usize),
    Cases { subject: Id, elim: Box<Eliminator> },
    Sort(Id),
    // An open successor keeps its predecessor for matching and the base
    // and length of the same chain for substitution.
    Next { prev: Id, base: Id, len: usize },
    Max(Id, Id),
    Bound { var: Id, domain: Id, result: Id },
    Pi { var: Id, domain: Id, result: Id },
    Lam { var: Id, body: Id },
    App(Id, Id),
    Builtin(WordOp),
    Binary(WordOp, Id, Id),
    Row(Vec<Field>),
    Record(Vec<(Symbol, Id)>),
    Projection(Id, Symbol),
}

pub const U32: Id = 0;
pub const ZERO: Id = 1;
pub const TYPE: Id = 2;
pub const UNIT_TYPE: Id = 4;
pub const UNIT: Id = 5;
pub const BOOL: Id = 7;
pub const NAT: Id = 11;
pub const U8: Id = 12;
pub const BYTES: Id = 13;
pub const MEMORY: Id = 14;
pub const FOLD_BYTES: Id = 15;
pub const FLOAT32: Id = 16;
pub const FLOAT64: Id = 17;
pub const U64: Id = 18;
pub const U16: Id = 19;
pub const I8: Id = 20;
pub const I16: Id = 21;
pub const I32: Id = 22;
pub const I64: Id = 23;

// Constructor slots follow the same sorted key order as user families.
const NAT_SUCCESSOR: usize = 0;
const NAT_ZERO: usize = 1;
const BOOL_KEYS: [&str; 2] = ["False", "True"];

pub fn bool_index(value: bool) -> usize {
    let key = if value { "True" } else { "False" };
    BOOL_KEYS
        .binary_search(&key)
        .expect("standard Bool constructor")
}

// Keep the node and its sorted free variables at the same slot. A growing
// arena only moves the block directory, even when the next slot crosses
// a power of two and the old nodes still occupy most of a guest's heap.
#[derive(Debug, Clone)]
struct StoredTerm {
    node: Node,
    free: Box<[Id]>,
}

const BLOCK: usize = 256;

#[derive(Debug, Clone, Default)]
struct Terms {
    blocks: Vec<Vec<StoredTerm>>,
    len: usize,
}

impl Terms {
    fn len(&self) -> usize {
        self.len
    }

    fn push(&mut self, term: StoredTerm) {
        if self.len.is_multiple_of(BLOCK) {
            self.blocks.push(Vec::with_capacity(BLOCK));
        }
        self.blocks[self.len / BLOCK].push(term);
        self.len += 1;
    }
}

impl core::ops::Index<Id> for Terms {
    type Output = StoredTerm;

    fn index(&self, id: Id) -> &StoredTerm {
        &self.blocks[id / BLOCK][id % BLOCK]
    }
}

impl core::ops::IndexMut<Id> for Terms {
    fn index_mut(&mut self, id: Id) -> &mut StoredTerm {
        &mut self.blocks[id / BLOCK][id % BLOCK]
    }
}

#[derive(Debug, Clone)]
pub struct Kernel {
    terms: Terms,
    // A shared arm must stay shared when several branches use it.
    // (body, variable, argument) names the application until its first
    // demand, then the result of the same capture-avoiding substitution.
    delayed_arms: BTreeMap<(Id, Id, Id), Id>,
    max_nodes: usize,
    remaining: usize,
    // Only the closed, checked definition from the numeric profile can take this shortcut.
    pub(crate) gcd: Option<Item>,
    // Source checking and proof replay in this arena must use the same
    // nominal literal types, including the witness for reduced fractions.
    pub(crate) int: Option<Id>,
    pub(crate) rat: Option<(Id, Item)>,
    pub(crate) distance_step: Option<Id>,
    pub(crate) word_nat_u64: Option<Id>,
    bits: Option<bits::BitProfile>,
    pub(crate) indices: Option<IndexProfile>,
    pub(crate) symbols: Option<Box<SymbolProfile>>,
    pub(crate) sequences: Option<SequenceProfile>,
}

impl Kernel {
    pub fn new(limits: Limits) -> Result<Self> {
        let mut k = Self {
            terms: Terms::default(),
            delayed_arms: BTreeMap::new(),
            max_nodes: limits.nodes,
            remaining: limits.steps,
            gcd: None,
            int: None,
            rat: None,
            distance_step: None,
            word_nat_u64: None,
            bits: None,
            indices: None,
            symbols: None,
            sequences: None,
        };
        assert_eq!(k.put(Node::Atom)?, U32);
        assert_eq!(k.put(Node::Natural(Nat::Small(0)))?, ZERO);
        assert_eq!(k.put(Node::Sort(ZERO))?, TYPE);
        for (slot, keys) in [(UNIT_TYPE, &["unit"][..]), (BOOL, &BOOL_KEYS[..])] {
            let self_var = k.put(Node::Var)?;
            let family = k.put(Node::Family(Box::new(FamilyDef {
                expansion: None,
                head_type: TYPE,
                self_var,
                parameters: 0,
                local_order: Box::default(),
                constructors: keys.iter().map(|&key| (key.into(), self_var)).collect(),
            })))?;
            assert_eq!(family, slot);
            if slot == UNIT_TYPE {
                let unit = k.put(Node::Constructor(family, 0))?;
                assert_eq!(unit, UNIT);
            }
        }
        let self_var = k.put(Node::Var)?;
        let var = k.put(Node::Var)?;
        let successor = k.put(Node::Pi {
            var,
            domain: self_var,
            result: self_var,
        })?;
        let nat = k.put(Node::Family(Box::new(FamilyDef {
            expansion: None,
            head_type: TYPE,
            self_var,
            parameters: 0,
            local_order: Box::default(),
            constructors: alloc::vec![("S".into(), successor), ("Zero".into(), self_var)],
        })))?;
        assert_eq!(nat, NAT);
        for id in [
            U8, BYTES, MEMORY, FOLD_BYTES, FLOAT32, FLOAT64, U64, U16, I8, I16, I32, I64,
        ] {
            assert_eq!(k.put(Node::Atom)?, id);
        }
        // The fixed inputs have their own bounded setup cost. A small
        // source budget can still check a numeral without loading .std.
        let before = k.terms.len();
        let remaining = k.remaining;
        k.max_nodes = before + 4096;
        k.remaining = 32_768;
        for (slot, expansion) in crate::check::base::check(&mut k)? {
            let Node::Family(def) = &mut k.terms[slot].node else {
                unreachable!()
            };
            def.expansion = Some(expansion);
        }
        k.max_nodes = limits.nodes.saturating_add(k.terms.len() - before);
        k.remaining = remaining;
        Ok(k)
    }

    pub(crate) fn with_standard_profile<T>(
        &mut self,
        build: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Result<T> {
        let before = self.terms.len();
        let max_nodes = self.max_nodes;
        let remaining = self.remaining;
        // shortcut: fixed standard definitions get 16,384 nodes and 65,536 steps; raise these if their checked source grows.
        self.max_nodes = before.saturating_add(16_384);
        self.remaining = 65_536;
        let result = build(self);
        self.max_nodes = max_nodes.saturating_add(self.terms.len() - before);
        self.remaining = remaining;
        result
    }

    // Only the successor arm of the profile's checked distance function
    // may use the shortcut. Its two lambda parameters are the limit and n.
    pub fn checked_distance_step(&self, distance: Id) -> Result<Id> {
        if let Node::Lam { var: limit, body } = *self.get(distance)
            && let Node::Lam { var, body } = *self.get(body)
            && let Node::Cases { subject, ref elim } = *self.get(body)
            && subject == var
            && elim.family == NAT
            && elim.recursive
            && elim.arm(NAT_ZERO)? == limit
            && self.terms[elim.arm(NAT_SUCCESSOR)?].free.is_empty()
        {
            return elim.arm(NAT_SUCCESSOR);
        }
        Err(Diagnostic::new(0..0, "invalid scalar distance function"))
    }

    // Qualified constants need the same types even when no local names them.
    pub fn primitive_type(&mut self, value: Id) -> Result<Id> {
        match value {
            _ if word_type(value).is_some() => Ok(TYPE),
            FLOAT32 | FLOAT64 | BYTES => Ok(TYPE),
            MEMORY => self.arrows(&[TYPE], TYPE),
            FOLD_BYTES => {
                let step = self.arrows(&[U32, U8], U32)?;
                let action = self.apply(MEMORY, U32, 0)?;
                self.arrows(&[step, U32, BYTES], action)
            }
            _ => Err(Diagnostic::new(0..0, "unknown primitive constant")),
        }
    }

    pub fn get(&self, id: Id) -> &Node {
        &self.terms[id].node
    }

    pub fn step(&mut self, depth: usize) -> Result<()> {
        if depth > NORMALIZATION_DEPTH_LIMIT {
            return Err(Diagnostic::limit("normalization depth limit exceeded"));
        }
        self.spend(1)
    }

    pub fn spend(&mut self, steps: usize) -> Result<()> {
        self.remaining = self
            .remaining
            .checked_sub(steps)
            .ok_or_else(|| Diagnostic::limit("checking step limit exceeded"))?;
        Ok(())
    }

    pub(crate) fn remaining_steps(&self) -> usize {
        self.remaining
    }

    pub(crate) fn available_nodes(&self) -> usize {
        self.max_nodes.saturating_sub(self.terms.len())
    }

    // DECISION(2026-12-29): Renew retained-step limits above the committed arena. Why: spending one lifetime budget would make a valid session permanently unusable.
    pub(crate) fn renew_budget(&mut self, limits: Limits) {
        self.remaining = limits.steps;
        self.max_nodes = self.terms.len().saturating_add(limits.nodes);
    }

    // Every child already has its set. Charge for the slots we copy even
    // when a binder hides them or two children have a common variable.
    fn free_slots(&mut self, node: &Node) -> Result<Box<[Id]>> {
        use Node::*;
        let mut slots = Vec::new();
        let mut add = |term: Id, bound: Option<Id>| -> Result<()> {
            self.spend(self.terms[term].free.len())?;
            slots.extend(
                self.terms[term]
                    .free
                    .iter()
                    .copied()
                    .filter(|s| Some(*s) != bound),
            );
            Ok(())
        };
        match node {
            Var => slots.push(self.terms.len()),
            Atom
            | Parameter(_)
            | Count(_)
            | Literal(_)
            | Natural(_)
            | Position { .. }
            | Word(..)
            | Cast(..)
            | Float32(_)
            | Float64(_)
            | Builtin(_) => {}
            Next { prev: t, .. } | Sort(t) | Constructor(t, _) => add(*t, None)?,
            Projection(t, key) => {
                add(*t, None)?;
                if let Symbol::Open(key) = key {
                    add(*key, None)?;
                }
            }
            Lam { var: x, body: t } => add(*t, Some(*x))?,
            Max(l, r) | App(l, r) | Binary(_, l, r) => {
                add(*l, None)?;
                add(*r, None)?;
            }
            Bound {
                var,
                domain,
                result,
            }
            | Pi {
                var,
                domain,
                result,
            } => {
                add(*domain, None)?;
                add(*result, Some(*var))?;
            }
            Row(row) => {
                let mut bound = BTreeSet::new();
                for f in row {
                    if let Symbol::Open(key) = f.name {
                        self.spend(self.terms[key].free.len())?;
                        slots.extend(
                            self.terms[key]
                                .free
                                .iter()
                                .copied()
                                .filter(|s| !bound.contains(s)),
                        );
                    }
                    self.spend(self.terms[f.ty].free.len())?;
                    slots.extend(
                        self.terms[f.ty]
                            .free
                            .iter()
                            .copied()
                            .filter(|s| !bound.contains(s)),
                    );
                    bound.insert(f.var);
                }
            }
            Record(fields) => {
                for (key, v) in fields {
                    if let Symbol::Open(key) = key {
                        add(*key, None)?;
                    }
                    add(*v, None)?;
                }
            }
            Cases { subject, elim } => {
                add(elim.family, None)?;
                add(*subject, None)?;
                add(elim.motive, None)?;
                for &arm in &elim.arms {
                    add(arm, None)?
                }
            }
            Family(def) => {
                add(def.head_type, None)?;
                for (_, sig) in &def.constructors {
                    add(*sig, Some(def.self_var))?
                }
            }
        }
        slots.sort_unstable();
        slots.dedup();
        Ok(slots.into_boxed_slice())
    }

    pub fn free_variables(&mut self, term: Id) -> Result<&[Id]> {
        self.spend(self.terms[term].free.len())?;
        Ok(&self.terms[term].free)
    }

    fn unaffected(&self, term: Id, key: Id) -> bool {
        term < key
            || matches!(self.get(key), Node::Var)
                && self.terms[term].free.binary_search(&key).is_err()
    }

    // A variable substitution cannot change a closed subtree. The emitter
    // can also replace whole expressions, even inside a closed term.
    // FAILED(2026-12-18): Skipping every open term missing the substituted variable -> the 4096-byte lookup exceeded its node budget. Now: reuse open arms through the scoped rewrite cache.
    fn can_skip_substitution(&mut self, term: Id, map: &Substitution) -> Result<bool> {
        let Some((&first, _)) = map.first_key_value() else {
            return Ok(true);
        };
        if term < first {
            return Ok(true);
        }
        if !self.terms[term].free.is_empty() {
            return Ok(false);
        }
        // The visit already paid for the first key.
        self.spend(map.len() - 1)?;
        Ok(map.keys().all(|&key| self.unaffected(term, key)))
    }

    // A dependent field can hold a large subtree independent of its siblings.
    // Drop their substitutions before descending into the next row or arrow.
    // Emission can replace a whole expression, so keep non-variable keys.
    fn restrict(&mut self, term: Id, map: &Substitution) -> Result<Option<Substitution>> {
        if !matches!(self.get(term), Node::Row(_) | Node::Pi { .. }) {
            return Ok(None);
        }
        self.spend(map.len())?;
        let keep = |k: Id| !self.unaffected(term, k);
        if map.keys().all(|&k| keep(k)) {
            return Ok(None);
        }
        Ok(Some(Substitution::new(
            map.iter()
                .filter_map(|(&k, &v)| keep(k).then_some((k, v)))
                .collect(),
        )))
    }

    pub fn put(&mut self, node: Node) -> Result<Id> {
        debug_assert!(
            !matches!(node, Node::Word(ty, bits) if bits > word_type(ty).unwrap().mask())
        );
        debug_assert!(!matches!(node, Node::Constructor(NAT, NAT_ZERO)));
        debug_assert!(
            !matches!(node, Node::Next { prev: x, .. } if matches!(self.get(x), Node::Natural(_)))
        );
        if let Node::Natural(Nat::Large(n)) | Node::Count(Nat::Large(n)) = &node {
            self.spend(n.bytes().len())?;
        }
        if self.terms.len() >= self.max_nodes {
            return Err(Diagnostic::limit("term limit exceeded"));
        }
        let mut keys = BTreeSet::new();
        let open_with_other_fields = match &node {
            Node::Row(fields) if fields.len() > 1 => fields
                .iter()
                .any(|field| matches!(field.name, Symbol::Open(_))),
            Node::Record(fields) if fields.len() > 1 => {
                fields.iter().any(|(key, _)| matches!(key, Symbol::Open(_)))
            }
            _ => false,
        };
        if open_with_other_fields {
            return Err(Diagnostic::new(0..0, "open key needs a single field"));
        }
        let duplicate = match &node {
            Node::Row(fields) => fields.iter().any(|f| !keys.insert(&f.name)),
            Node::Record(fields) => fields.iter().any(|(key, _)| !keys.insert(key)),
            _ => false,
        };
        if duplicate {
            return Err(Diagnostic::new(0..0, "duplicate record key"));
        }
        let id = self.terms.len();
        let free = self.free_slots(&node)?;
        self.terms.push(StoredTerm { node, free });
        Ok(id)
    }

    pub fn natural(&mut self, n: Nat) -> Result<Id> {
        if matches!(n, Nat::Small(0)) {
            Ok(ZERO)
        } else {
            self.put(Node::Natural(n))
        }
    }

    // A closed numeral uses its magnitude. Only successors of a neutral
    // expression contribute to this count.
    pub fn open_successors(&self, value: Id) -> (Id, usize) {
        match *self.get(value) {
            Node::Next { base, len, .. } => (base, len),
            _ => (value, 0),
        }
    }

    pub fn next(&mut self, a: Id) -> Result<Id> {
        if let Node::Natural(n) = self.get(a) {
            let next = n.clone().successor(self)?;
            self.natural(next)
        } else {
            let (base, len) = self.open_successors(a);
            self.put(Node::Next {
                prev: a,
                base,
                len: len + 1,
            })
        }
    }

    pub fn predecessor(&mut self, n: Nat) -> Result<Id> {
        let previous = n.remove(self, 1)?;
        self.natural(previous)
    }

    // Keep partially applied profile functions intact until their inputs are known.
    fn lambda(&self, f: Id) -> Option<(Id, Id)> {
        match *self.get(f) {
            Node::Lam { var, body } if !self.delayed_profile(f) => Some((var, body)),
            _ => None,
        }
    }

    pub fn apply(&mut self, f: Id, arg: Id, depth: usize) -> Result<Id> {
        match self.prepare_application(f, arg, depth)? {
            Evaluation::Value(value) => Ok(value),
            Evaluation::Body(body, map) => {
                self.rebuild(body, &map, &mut RewriteMemo::new(), depth + 1)
            }
        }
    }

    fn prepare_application(&mut self, f: Id, arg: Id, depth: usize) -> Result<Evaluation> {
        self.step(depth)?;
        if matches!(self.get(arg), Node::Literal(_))
            && let Some(value) = self.literal_symbol(f, arg)?
        {
            return Ok(Evaluation::Value(value));
        }
        if let Some((var, body)) = self.lambda(f) {
            if body < var {
                return Ok(Evaluation::Value(body));
            }
            // A fold can apply its previous answer to S x under the same
            // binder x. For (S^i x)[x := S^j x], extend the longer chain.
            // A different base, even one mentioning x, needs substitution.
            let (base, len) = self.open_successors(body);
            if base == var && len > 0 {
                let (other, count) = self.open_successors(arg);
                if other == var && count < len {
                    self.spend(count)?;
                    let mut value = body;
                    for _ in 0..count {
                        value = self.next(value)?;
                    }
                    return Ok(Evaluation::Value(value));
                }
            }
            let map = Substitution::new(BTreeMap::from([(var, arg)]));
            return Ok(Evaluation::Body(body, map));
        }
        self.apply_head(f, arg, depth).map(Evaluation::Value)
    }

    fn apply_head(&mut self, f: Id, arg: Id, depth: usize) -> Result<Id> {
        if let Some(p) = self.indices {
            if p.lookup_args::<2>(self, f).is_some() {
                if self.terms[f].free.is_empty() {
                    // A match on a variable stays stuck until substitution.
                    if matches!(self.get(arg), Node::Var) {
                        return self.put(Node::App(f, arg));
                    }
                    if self.branded_args::<4>(arg, p.cons).is_some() {
                        let reader = self.put(Node::App(f, arg))?;
                        if self.terms[arg].free.is_empty() {
                            return Ok(reader);
                        }
                        // Expose open fields now so reduction can drop unused slots.
                        return self.unfold_profile(reader, depth + 1);
                    }
                }
                let function = self.unfold_profile(f, depth + 1)?;
                return self.apply(function, arg, depth + 1);
            }
            if let Some([a, _, xs]) = p.lookup_args(self, f) {
                if matches!(self.get(arg), Node::Var) {
                    return self.put(Node::App(f, arg));
                }
                if let Some(x) = p.vector_element(self, a, xs, arg, depth)? {
                    return Ok(x);
                }
                let function = self.unfold_profile(f, depth + 1)?;
                return self.apply(function, arg, depth + 1);
            }
        }
        match *self.get(f) {
            Node::Cast(source, dest) => match (source, dest, self.get(arg)) {
                (FLOAT32, U32, Node::Float32(n)) => self.put(Node::Word(U32, u64::from(*n))),
                (U32, FLOAT32, Node::Word(U32, n)) => self.put(Node::Float32(*n as u32)),
                (FLOAT64, U64, Node::Float64(n)) => self.put(Node::Word(U64, *n)),
                (U64, FLOAT64, Node::Word(U64, n)) => self.put(Node::Float64(*n)),
                (_, _, Node::Word(ty, n)) if *ty == source => {
                    let from = word_type(source).unwrap();
                    let to = word_type(dest).unwrap();
                    let bits = if from.signed && to.bits > from.bits {
                        from.sign_extend(*n) as u64
                    } else {
                        *n
                    };
                    self.put(to.wrap(bits))
                }
                _ => self.put(Node::App(f, arg)),
            },
            Node::Constructor(owner, index)
                if self
                    .symbols
                    .as_ref()
                    .is_some_and(|p| owner == p.count && index == p.successor) =>
            {
                if let Some(n) = self.count_value(arg) {
                    let next = n.successor(self)?;
                    self.put(Node::Count(next))
                } else {
                    self.put(Node::App(f, arg))
                }
            }
            Node::Constructor(NAT, NAT_SUCCESSOR) => self.next(arg),
            Node::App(head, width) if self.bits.is_some_and(|p| p.residue == head) => {
                self.bit_residue(f, width, arg, depth)
            }
            Node::App(head, _) if self.bits.is_some_and(|p| p.value == head) => {
                // Reading the index must not expand a pending residue while
                // a generic function still has a width or payload to supply.
                if self.is_bit_call(arg) {
                    return self.put(Node::App(f, arg));
                }
                let partial = self.unfold_profile(f, depth + 1)?;
                self.apply(partial, arg, depth + 1)
            }
            Node::App(head, n) if self.indices.is_some_and(|p| p.check.value == head) => {
                self.indices.unwrap().evaluate(self, f, n, arg, depth)
            }
            Node::App(head, a) if self.is_gcd(head) => {
                if let (Node::Natural(x), Node::Natural(y)) = (self.get(a), self.get(arg)) {
                    let (x, y) = (x.clone(), y.clone());
                    let gcd = x.gcd(self, &y, depth)?;
                    return self.natural(gcd);
                }
                // The checked definition recurses on the second argument.
                // If it exposes a constructor, unfold even for an unknown
                // dividend. Otherwise keep the call for later substitution.
                if matches!(self.get(arg), Node::Natural(_) | Node::Next { .. }) {
                    let partial = self.unfold_profile(f, depth + 1)?;
                    return self.apply(partial, arg, depth + 1);
                }
                self.put(Node::App(f, arg))
            }
            Node::App(head, a) if matches!(self.get(head), Node::Builtin(_)) => {
                let Node::Builtin(op) = *self.get(head) else {
                    unreachable!()
                };
                self.binary(op, a, arg)
            }
            _ => self.put(Node::App(f, arg)),
        }
    }

    fn is_gcd(&self, id: Id) -> bool {
        self.gcd.is_some_and(|gcd| gcd.value == id)
    }

    // Conversion can compare a suspended call with the ordinary recursor.
    fn delayed_profile(&self, f: Id) -> bool {
        self.is_gcd(f)
            || self
                .indices
                .is_some_and(|p| p.check.value == f || p.lookup.value == f)
            || self.bits.is_some_and(|p| p.residue == f || p.value == f)
    }

    pub(crate) fn unfold_profile(&mut self, term: Id, depth: usize) -> Result<Id> {
        let Node::App(f, arg) = *self.get(term) else {
            return Ok(term);
        };
        if self.delayed_profile(f) {
            let Node::Lam { var, body } = *self.get(f) else {
                return Err(Diagnostic::new(0..0, "expected a checked profile function"));
            };
            // At a positive bound expose just the successor arm. Its
            // induction hypothesis is checkIndex at the preceding bound.
            // The requested index can then select an arm before we recur.
            if self.indices.is_some_and(|p| p.check.value == f)
                && arg != ZERO
                && let Node::Natural(n) = self.get(arg)
                && let Node::Cases { subject, elim } = self.get(body)
                && *subject == var
                && elim.family == NAT
                && elim.recursive
            {
                let step = elim.arm(NAT_SUCCESSOR)?;
                let prev = self.predecessor(n.clone())?;
                let ih = self.apply(f, prev, depth)?;
                let step = self.replace(step, var, arg, depth)?;
                return self.apply_fields(step, &[prev, ih], depth);
            }
            return self.replace(body, var, arg, depth);
        }
        if matches!(*self.get(f), Node::App(head, _) if self.delayed_profile(head)) {
            let partial = self.unfold_profile(f, depth + 1)?;
            return self.apply(partial, arg, depth + 1);
        }
        if let Some(p) = self.indices {
            if let Some([a, _, _]) = p.lookup_args(self, term) {
                let reader = self.unfold_profile(f, depth + 1)?;
                // Reduce the open prefix with the original arm. The next
                // reader can wait for its vector or position.
                if let Some([_, n, x, tail]) = self.branded_args(arg, p.cons)
                    && let Node::Lam { var, body } = *self.get(reader)
                    && let Node::Cases { subject, elim } = self.get(body)
                    && *subject == var
                    && elim.recursive
                    && let Some((_, slot, _)) = self.branded_constructor(p.cons)
                {
                    let arm = elim.arm(slot)?;
                    let arm = self.replace(arm, var, arg, depth)?;
                    let mut fields = alloc::vec![[n, x, tail]];
                    let (mut bound, mut rest) = (n, tail);
                    while !self.terms[rest].free.is_empty()
                        && let Some([_, k, y, ys]) = self.branded_args(rest, p.cons)
                    {
                        self.step(depth)?;
                        fields.push([k, y, ys]);
                        (bound, rest) = (k, ys);
                    }
                    let mut result =
                        self.specialize(p.lookup.value, &[a, bound, rest], depth + 1)?;
                    for [k, y, ys] in fields.into_iter().rev() {
                        result = self.apply_fields(arm, &[k, y, ys, result], depth)?;
                    }
                    return Ok(result);
                }
                return self.apply(reader, arg, depth + 1);
            }
            if p.lookup_args::<3>(self, f).is_some() {
                let reader = self.unfold_profile(f, depth + 1)?;
                return self.apply(reader, arg, depth + 1);
            }
        }
        Ok(term)
    }

    fn binary(&mut self, op: WordOp, a: Id, b: Id) -> Result<Id> {
        match (self.get(a), self.get(b)) {
            (Node::Word(t, x), Node::Word(u, y)) if *t == op.input && *u == op.input => {
                self.put(op.eval(*x, *y))
            }
            _ => self.put(Node::Binary(op, a, b)),
        }
    }

    // Expose one layer of a constructor value. Even a very large literal only
    // supplies one predecessor. A neutral successor already knows its arm.
    pub(crate) fn select_arm(
        &mut self,
        subject: Id,
        depth: usize,
    ) -> Result<Option<(usize, Vec<Id>)>> {
        let subject = self.expand_string(subject)?;
        let subject = if self.is_bit_call(subject) {
            self.unfold_profile(subject, depth + 1)?
        } else {
            subject
        };
        let subject = self.expand_position(subject)?;
        let (index, fields) = match *self.get(subject) {
            Node::Natural(Nat::Small(0)) => (NAT_ZERO, Vec::new()),
            Node::Natural(ref n) => (NAT_SUCCESSOR, alloc::vec![self.predecessor(n.clone())?]),
            Node::Next { prev: x, .. } => (NAT_SUCCESSOR, alloc::vec![x]),
            Node::Count(ref n) => {
                let previous = n.clone().remove(self, 1)?;
                (
                    self.key_profile()?.successor,
                    alloc::vec![self.count(previous)?],
                )
            }
            _ => {
                let (head, mut args) = self.spine(subject)?;
                let Node::Constructor(owner, index) = *self.get(head) else {
                    return Ok(None);
                };
                let parameters = self.family(owner)?.parameters;
                if args.len() < parameters {
                    return Err(Diagnostic::new(0..0, "missing constructor parameters"));
                }
                args.drain(..parameters);
                (index, args)
            }
        };
        Ok(Some((index, fields)))
    }

    // Bind all the fields and induction hypotheses before entering an
    // arm. A later field can decide a match on an earlier one's value.
    fn prepare_fields(
        &mut self,
        mut body: Id,
        fields: &[Id],
        ambient: &BTreeMap<Id, Id>,
        depth: usize,
    ) -> Result<Evaluation> {
        let mut bindings = BTreeMap::new();
        // Carry only free bindings. An unrelated replacement can force
        // the checker to rebuild an otherwise closed recursive call.
        for (&key, &arg) in ambient {
            if self.mentions(body, key)? {
                bindings.insert(key, arg);
            }
        }
        for (i, &field) in fields.iter().enumerate() {
            if !bindings.contains_key(&body)
                && let Some((var, next)) = self.lambda(body)
            {
                self.step(depth)?;
                bindings.insert(var, field);
                body = next;
            } else {
                // A replacement for the function itself takes precedence.
                let f = self.rewrite(body, &bindings, depth + 1)?;
                return self
                    .specialize(f, &fields[i..], depth)
                    .map(Evaluation::Value);
            }
        }
        if bindings
            .first_key_value()
            .is_none_or(|(&min, _)| body < min)
        {
            return Ok(Evaluation::Value(body));
        }
        Ok(Evaluation::Body(body, Substitution::new(bindings)))
    }

    // Only an arm of a stuck, nonrecursive Bool match can contain a
    // suspended beta step. The ordinary Lam and App nodes already track
    // scope and protect the argument from capture. A partial gcd call is
    // handled separately by lambda().
    fn delayed(&self, arm: Id) -> Option<(Id, Id, Id)> {
        let Node::App(f, arg) = *self.get(arm) else {
            return None;
        };
        let (var, body) = self.lambda(f)?;
        Some((body, var, arg))
    }

    pub(crate) fn force_arm(&mut self, arm: Id, depth: usize) -> Result<Id> {
        let Some(key @ (body, var, arg)) = self.delayed(arm) else {
            return Ok(arm);
        };
        self.step(depth)?;
        if let Some(&known) = self.delayed_arms.get(&key)
            && known != arm
        {
            return Ok(known);
        }
        let value = self.replace(body, var, arg, depth + 1)?;
        self.delayed_arms.insert(key, value);
        Ok(value)
    }

    // Look through the parameters and arguments of a continuation. Keep
    // ordinary arithmetic eager so it shares work with the condition.
    fn returns_choice(&mut self, mut head: Id) -> Result<bool> {
        loop {
            self.step(0)?;
            match *self.get(head) {
                Node::Cases { .. } => return Ok(true),
                Node::App(f, _) => head = f,
                Node::Lam { body, .. } => head = body,
                _ => return Ok(false),
            }
        }
    }

    // The subject and motive have already been rewritten. A later input
    // can select one arm without evaluating the other. A suspension must
    // report exactly the same free variables as the reduced arm.
    fn delay_arms(
        &mut self,
        elim: &mut Eliminator,
        map: &Substitution,
        memo: &RewriteMemo,
        d: usize,
    ) -> Result<bool> {
        if elim.family != BOOL || elim.recursive {
            return Ok(false);
        }
        let [left, right] = &mut elim.arms[..] else {
            return Ok(false);
        };
        let pending = self.delayed(*left).is_some() || self.delayed(*right).is_some();
        if pending {
            // Never stack suspensions. Variable substitution can traverse
            // the application directly. A replacement by expression identity
            // must see the arm after its local binding has taken effect.
            self.spend(map.len())?;
            if map.keys().any(|&key| !matches!(self.get(key), Node::Var)) {
                *left = self.force_arm(*left, d)?;
                *right = self.force_arm(*right, d)?;
                return Ok(false);
            }
        }
        if left == right {
            return Ok(false);
        }
        // Open word arithmetic cannot expose a constructor or function.
        if !pending
            && map.len() == 1
            && let Some((&var, &x)) = map.first_key_value()
            && matches!(self.get(var), Node::Var)
            && matches!(self.get(x), Node::Binary(op, ..) if op.result() != BOOL)
            && (self.returns_choice(*left)? || self.returns_choice(*right)?)
            // A test can inspect the very value one arm returns. Keep both
            // arms in this traversal so the other arm can reuse it too.
            && self.cached(*left, map, memo)?.is_none()
            && self.cached(*right, map, memo)?.is_none()
        {
            for arm in [left, right] {
                if self.mentions(*arm, var)? {
                    *arm = self.suspend_arm(*arm, var, x)?;
                }
            }
            return Ok(true);
        }
        // A numeral can start a recursor that discards other variables.
        // Suspend only an arm whose sole free slot the numeral fills.
        // The ordinary traversal skips that closed term while rewriting
        // the other arm. A whole-expression replacement must still run.
        for arm in [left, right] {
            if let [var] = *self.terms[*arm].free
                && var != *arm
                && let Some(&n) = map.get(&var)
                && matches!(self.get(n), Node::Natural(_))
                && self.delayed(*arm).is_none()
            {
                self.spend(map.len())?;
                if map.keys().any(|&key| !matches!(self.get(key), Node::Var)) {
                    return Ok(false);
                }
                *arm = self.suspend_arm(*arm, var, n)?;
            }
        }
        Ok(false)
    }

    fn suspend_arm(&mut self, body: Id, var: Id, arg: Id) -> Result<Id> {
        let key = (body, var, arg);
        if let Some(&known) = self.delayed_arms.get(&key) {
            return Ok(known);
        }
        let f = self.put(Node::Lam { var, body })?;
        let arm = self.put(Node::App(f, arg))?;
        self.delayed_arms.insert(key, arm);
        Ok(arm)
    }

    pub fn cases(&mut self, subject: Id, elim: Box<Eliminator>, depth: usize) -> Result<Id> {
        self.step(depth)?;
        if elim.recursive {
            let mut state = Reduction::new(subject, elim);
            loop {
                match state.advance(self, depth)? {
                    Evaluation::Value(value) => return Ok(value),
                    Evaluation::Body(body, map) => {
                        state.answer(self.rebuild(
                            body,
                            &map,
                            &mut RewriteMemo::new(),
                            depth + 2,
                        )?);
                    }
                }
            }
        }
        let Some((index, fields)) = self.select_arm(subject, depth)? else {
            return self.put(Node::Cases { subject, elim });
        };
        let arm = self.force_arm(elim.arm(index)?, depth)?;
        self.apply_fields(arm, &fields, depth + 1)
    }

    fn apply_fields(&mut self, f: Id, args: &[Id], depth: usize) -> Result<Id> {
        match self.prepare_fields(f, args, &BTreeMap::new(), depth)? {
            Evaluation::Value(value) => Ok(value),
            Evaluation::Body(body, map) => {
                self.rebuild(body, &map, &mut RewriteMemo::new(), depth + 1)
            }
        }
    }

    // A closed argument can select a branch that skips work on earlier inputs.
    // FAILED(2026-12-17): Substituting the final open argument with the rest -> the countdown grew from 72 branches to 210. Now: apply the open suffix separately to share continuations.
    pub fn apply_arguments(&mut self, f: Id, args: &[Id], depth: usize) -> Result<Id> {
        if let Some(p) = self.indices
            && f == p.lookup.value
            && let [a, _, xs, i, more @ ..] = args
            && let Some(x) = p.vector_element(self, *a, *xs, *i, depth)?
        {
            return self.specialize(x, more, depth);
        }
        let mut body = f;
        let mut count = 0;
        for (i, &arg) in args.iter().enumerate() {
            let Some((_, next)) = self.lambda(body) else {
                break;
            };
            // Literal adapters have a dedicated reduction in apply().
            if matches!(self.get(arg), Node::Literal(_)) {
                break;
            }
            if self.terms[arg].free.is_empty() {
                count = i + 1;
            }
            body = next;
        }
        if count < 2 {
            return self.specialize(f, args, depth);
        }
        let value = self.apply_fields(f, &args[..count], depth)?;
        self.specialize(value, &args[count..], depth)
    }

    pub fn project(&mut self, obj: Id, key: &Symbol) -> Result<Id> {
        if let Node::Record(fields) = self.get(obj) {
            return fields
                .iter()
                .find(|(k, _)| k == key)
                .map(|(_, v)| *v)
                .ok_or_else(|| Diagnostic::new(0..0, "missing value field"));
        }
        self.put(Node::Projection(obj, key.clone()))
    }

    pub fn field_type(&mut self, row: &[Field], obj: Id, key: &Symbol, depth: usize) -> Result<Id> {
        for (i, field) in row.iter().enumerate() {
            self.step(0)?;
            if &field.name == key {
                return self.open_field(row, obj, i, depth, &mut BTreeMap::new());
            }
        }
        Err(Diagnostic::new(0..0, alloc::format!("unknown field {key}")))
    }

    fn open_field(
        &mut self,
        row: &[Field],
        obj: Id,
        index: usize,
        depth: usize,
        projections: &mut BTreeMap<Symbol, Id>,
    ) -> Result<Id> {
        let ty = row[index].ty;
        if self.terms[ty].free.is_empty() {
            return Ok(ty);
        }
        self.spend(index)?;
        let mut mapping = BTreeMap::new();
        for earlier in &row[..index] {
            if self.unaffected(ty, earlier.var) {
                continue;
            }
            let projection = if let Some(&value) = projections.get(&earlier.name) {
                value
            } else {
                let value = self.project(obj, &earlier.name)?;
                projections.insert(earlier.name.clone(), value);
                value
            };
            mapping.insert(earlier.var, projection);
        }
        if mapping.is_empty() {
            Ok(ty)
        } else {
            self.rewrite(ty, &mapping, depth)
        }
    }

    // DECISION(2026-12-27): Match nonvariable keys by arena ID through ordinary binders. Why: emitters rewrite shared subterms. Rejected: structural matching (distinct nodes must remain distinct).
    //   Callers must ensure the replacement holds in each scope; rebuild a parent to change one occurrence.
    pub fn replace(&mut self, body: Id, var: Id, arg: Id, depth: usize) -> Result<Id> {
        if self.unaffected(body, var) {
            return Ok(body);
        }
        self.rewrite(body, &BTreeMap::from([(var, arg)]), depth)
    }

    // Match arms, field types and function results can share subterms.
    // Reuse one across scopes only if the changed bindings cannot affect it.
    fn cached(&mut self, term: Id, map: &Substitution, memo: &RewriteMemo) -> Result<Option<Id>> {
        let Some((old, value)) = memo.get(&term) else {
            return Ok(None);
        };
        if !Substitution::ptr_eq(old, map) {
            self.spend(old.len() + map.len())?;
            for &key in old.keys().chain(map.keys()) {
                if old.get(&key) != map.get(&key) && self.mentions(term, key)? {
                    return Ok(None);
                }
            }
        }
        Ok(Some(*value))
    }

    pub fn rewrite(&mut self, id: Id, map: &BTreeMap<Id, Id>, depth: usize) -> Result<Id> {
        self.rebuild(
            id,
            &Substitution::new(map.clone()),
            &mut RewriteMemo::new(),
            depth,
        )
    }

    fn rewrite_symbol(
        &mut self,
        symbol: &Symbol,
        map: &BTreeMap<Id, Id>,
        depth: usize,
    ) -> Result<Symbol> {
        let Symbol::Open(id) = symbol else {
            return Ok(symbol.clone());
        };
        let value = self.rewrite(*id, map, depth + 1)?;
        if let Some(symbol) = self.symbol(value)? {
            return Ok(symbol);
        }
        if matches!(self.get(value), Node::Var) {
            return Ok(Symbol::Open(value));
        }
        Err(Diagnostic::unsupported("computed open symbol key"))
    }

    fn rebuild(
        &mut self,
        id: Id,
        map: &Substitution,
        memo: &mut RewriteMemo,
        depth: usize,
    ) -> Result<Id> {
        // Walk operands left to right. A selected nonrecursive arm can
        // share cached terms with its siblings. A function or recursive
        // arm has its own arguments and cache until it returns.
        enum Pending {
            Right(Id, Id),
            Combine(Id, Id),
            Project(Id),
            Successor(Id),
            Subject(Id, bool),
            Save(Id),
            Binder(Id, Id),
            Domain(Id),
            Product(Id, Option<Id>, Id),
            Field(Id, Vec<(Symbol, Id)>, usize),
            Row(Id, Vec<Field>, usize, Substitution),
            Part(Id, Id, Box<Eliminator>, usize),
            Reduce(Id, Box<Reduction>),
            Answer(Id, Box<Reduction>),
            Restore(Substitution, Option<RewriteMemo>),
        }
        let mut map = map.clone();
        let mut pending = Vec::new();
        let mut term = id;
        let mut known_free = false;
        loop {
            let mut affected = core::mem::take(&mut known_free);
            let level = depth + usize::from(!pending.is_empty());
            self.step(level)?;
            if map.first_key_value().is_some_and(|(&min, _)| min < term)
                && let Some(smaller) = self.restrict(term, &map)?
            {
                pending.push(Pending::Restore(map, None));
                map = smaller;
            }
            let mut value = if let Some(&v) = map.get(&term) {
                v
            } else if let Some(v) = self.cached(term, &map, memo)? {
                v
            } else if self.is_gcd(term) || self.can_skip_substitution(term, &map)? {
                term
            } else {
                match *self.get(term) {
                    Node::Binary(_, a, b) | Node::App(a, b) | Node::Max(a, b) => {
                        pending.push(Pending::Right(term, b));
                        term = a;
                        continue;
                    }
                    Node::Next { prev: n, .. } => {
                        pending.push(Pending::Successor(term));
                        term = n;
                        continue;
                    }
                    Node::Projection(obj, _) => {
                        pending.push(Pending::Project(term));
                        term = obj;
                        continue;
                    }
                    Node::Cases { subject, ref elim } => {
                        pending.push(Pending::Subject(term, elim.recursive));
                        term = subject;
                        continue;
                    }
                    Node::Row(ref fields) => {
                        let mut fields = fields.clone();
                        for field in &mut fields {
                            field.name = self.rewrite_symbol(&field.name, &map, level)?;
                        }
                        if let Some(first) = fields.first() {
                            let next = first.ty;
                            pending.push(Pending::Row(term, fields, 0, map.clone()));
                            term = next;
                            continue;
                        }
                        term
                    }
                    Node::Record(ref fields) => {
                        let mut fields = fields.clone();
                        for (key, _) in &mut fields {
                            *key = self.rewrite_symbol(key, &map, level)?;
                        }
                        if let Some(&(_, first)) = fields.first() {
                            pending.push(Pending::Field(term, fields, 0));
                            term = first;
                            continue;
                        }
                        term
                    }
                    Node::Pi { domain, .. } | Node::Bound { domain, .. } => {
                        pending.push(Pending::Domain(term));
                        term = domain;
                        continue;
                    }
                    Node::Lam { var, body } => {
                        for &key in map.keys().rev() {
                            if affected {
                                break;
                            }
                            affected = self.mentions(term, key)?;
                        }
                        if !affected {
                            memo.insert(term, (map.clone(), term));
                            term
                        } else {
                            if let Some((fresh, inner)) = self.rename_binder(var, &map)? {
                                pending.push(Pending::Binder(term, fresh));
                                pending.push(Pending::Restore(map, Some(core::mem::take(memo))));
                                map = inner;
                            } else {
                                // A key free in this binder is free in its body.
                                // Avoid scanning a chain of binders repeatedly.
                                known_free = true;
                                pending.push(Pending::Binder(term, var));
                            }
                            term = body;
                            continue;
                        }
                    }
                    _ => self.rebuild_other(term, &map, memo, level)?,
                }
            };
            loop {
                let Some(frame) = pending.pop() else {
                    return Ok(value);
                };
                let d = depth + 1 + usize::from(!pending.is_empty());
                let parent = match frame {
                    Pending::Right(parent, rhs) => {
                        pending.push(Pending::Combine(parent, value));
                        term = rhs;
                        break;
                    }
                    Pending::Combine(parent, lhs) => {
                        value = match *self.get(parent) {
                            Node::Binary(op, ..) => self.binary(op, lhs, value)?,
                            Node::App(..) => match self.prepare_application(lhs, value, d)? {
                                Evaluation::Value(v) => {
                                    // DECISION(2026-12-29): Reuse an unchanged stuck application after substitution. Why: fresh IDs duplicate shared arithmetic plans. Rejected: skipping application preparation (it can beta-reduce).
                                    match (self.get(parent), self.get(v)) {
                                        (Node::App(old_f, old_arg), Node::App(f, arg))
                                            if old_f == f && old_arg == arg =>
                                        {
                                            parent
                                        }
                                        _ => v,
                                    }
                                }
                                Evaluation::Body(body, bindings) => {
                                    pending.push(Pending::Save(parent));
                                    pending
                                        .push(Pending::Restore(map, Some(core::mem::take(memo))));
                                    map = bindings;
                                    term = body;
                                    break;
                                }
                            },
                            Node::Max(..) => self.max(lhs, value)?,
                            _ => unreachable!(),
                        };
                        parent
                    }
                    Pending::Successor(parent) => {
                        value = match *self.get(parent) {
                            Node::Next { prev: old, .. } if old == value => parent,
                            _ => self.next(value)?,
                        };
                        parent
                    }
                    Pending::Project(parent) => {
                        let Node::Projection(_, ref key) = *self.get(parent) else {
                            unreachable!()
                        };
                        let key = self.rewrite_symbol(&key.clone(), &map, d)?;
                        value = self.project(value, &key)?;
                        parent
                    }
                    Pending::Subject(parent, recursive) => {
                        let selected = if recursive {
                            None
                        } else {
                            self.select_arm(value, depth)?
                        };
                        let Node::Cases { ref elim, .. } = *self.get(parent) else {
                            unreachable!()
                        };
                        if let Some((index, fields)) = selected {
                            term = self.force_arm(elim.arm(index)?, d)?;
                            if fields.is_empty() {
                                pending.push(Pending::Save(parent));
                                break;
                            }
                            match self.prepare_fields(term, &fields, &map, depth + 1)? {
                                Evaluation::Value(v) => value = v,
                                Evaluation::Body(body, bindings) => {
                                    pending.push(Pending::Save(parent));
                                    pending.push(Pending::Restore(map, None));
                                    map = bindings;
                                    term = body;
                                    break;
                                }
                            }
                            parent
                        } else {
                            term = elim.family;
                            pending.push(Pending::Part(parent, value, elim.clone(), 0));
                            break;
                        }
                    }
                    Pending::Save(parent) => parent,
                    Pending::Binder(parent, var) => {
                        value = self.put(Node::Lam { var, body: value })?;
                        parent
                    }
                    Pending::Domain(parent) => {
                        // Only the result is under the binder. Keep the cache
                        // so both occurrences of T in (x : T) -> G T x can
                        // reuse the rewritten domain.
                        let (Node::Pi { var, result, .. } | Node::Bound { var, result, .. }) =
                            *self.get(parent)
                        else {
                            unreachable!()
                        };
                        if let Some((fresh, inner)) = self.rename_binder(var, &map)? {
                            pending.push(Pending::Product(parent, Some(fresh), value));
                            pending.push(Pending::Restore(map, None));
                            map = inner;
                        } else {
                            pending.push(Pending::Product(parent, None, value));
                        }
                        term = result;
                        break;
                    }
                    Pending::Product(parent, fresh, domain) => {
                        let (Node::Pi {
                            var,
                            domain: old,
                            result,
                        }
                        | Node::Bound {
                            var,
                            domain: old,
                            result,
                        }) = *self.get(parent)
                        else {
                            unreachable!()
                        };
                        if fresh.is_none() && old == domain && result == value {
                            value = parent;
                        } else {
                            let var = fresh.unwrap_or(var);
                            value = if matches!(self.get(parent), Node::Bound { .. }) {
                                self.bound(var, domain, value)?
                            } else {
                                self.put(Node::Pi {
                                    var,
                                    domain,
                                    result: value,
                                })?
                            };
                        }
                        parent
                    }
                    Pending::Row(parent, mut row, index, outer) => {
                        row[index].ty = value;
                        if index + 1 < row.len() {
                            if let Some((fresh, inner)) =
                                self.rename_binder(row[index].var, &map)?
                            {
                                row[index].var = fresh;
                                map = inner;
                            }
                            term = row[index + 1].ty;
                            pending.push(Pending::Row(parent, row, index + 1, outer));
                            break;
                        }
                        map = outer;
                        let Node::Row(original) = self.get(parent) else {
                            unreachable!()
                        };
                        value = if row
                            .iter()
                            .zip(original)
                            .all(|(a, b)| a.name == b.name && a.ty == b.ty && a.var == b.var)
                        {
                            parent
                        } else {
                            self.put(Node::Row(row))?
                        };
                        parent
                    }
                    Pending::Field(parent, mut fields, index) => {
                        fields[index].1 = value;
                        if let Some(&(_, next)) = fields.get(index + 1) {
                            term = next;
                            pending.push(Pending::Field(parent, fields, index + 1));
                            break;
                        }
                        let Node::Record(original) = self.get(parent) else {
                            unreachable!()
                        };
                        value = if fields.iter().zip(original).all(|(a, b)| a == b) {
                            parent
                        } else {
                            self.put(Node::Record(fields))?
                        };
                        parent
                    }
                    Pending::Part(parent, subject, mut elim, index) => {
                        *elim.part_mut(index).unwrap() = value;
                        if !(index == 1 && self.delay_arms(&mut elim, &map, memo, d)?)
                            && let Some(&mut next) = elim.part_mut(index + 1)
                        {
                            term = next;
                            pending.push(Pending::Part(parent, subject, elim, index + 1));
                            break;
                        }
                        self.step(d)?;
                        // DECISION(2026-12-27): Reuse an unchanged open match after substitution. Why: rebuilding shared arms can exhaust the term limit before a small Nat plan is emitted.
                        if !elim.recursive
                            && matches!(self.get(parent), Node::Cases { subject: old_subject, elim: old }
                                if *old_subject == subject && old == &elim)
                        {
                            value = parent;
                            parent
                        } else if elim.recursive {
                            pending.push(Pending::Reduce(
                                parent,
                                Box::new(Reduction::new(subject, elim)),
                            ));
                            continue;
                        } else {
                            // A known nonrecursive subject already selected its arm.
                            value = self.put(Node::Cases { subject, elim })?;
                            parent
                        }
                    }
                    Pending::Reduce(parent, mut state) => {
                        match state.advance(self, d)? {
                            Evaluation::Value(v) => {
                                // DECISION(2026-12-27): Keep the identity of an unchanged stuck fold. Why: fresh IDs multiply shared Nat plans during substitution.
                                value = match (self.get(parent), self.get(v)) {
                                    (
                                        Node::Cases {
                                            subject: old_subject,
                                            elim: old,
                                        },
                                        Node::Cases { subject, elim },
                                    ) if old_subject == subject && old == elim => parent,
                                    _ => v,
                                };
                            }
                            Evaluation::Body(body, bindings) => {
                                pending.push(match state.continuation() {
                                    Some(next) => Pending::Answer(parent, next),
                                    None => Pending::Save(parent),
                                });
                                pending.push(Pending::Restore(map, Some(core::mem::take(memo))));
                                map = bindings;
                                term = body;
                                break;
                            }
                        }
                        parent
                    }
                    Pending::Answer(parent, mut state) => {
                        state.answer(value);
                        pending.push(Pending::Reduce(parent, state));
                        continue;
                    }
                    Pending::Restore(outer, cache) => {
                        map = outer;
                        if let Some(cache) = cache {
                            *memo = cache;
                        }
                        continue;
                    }
                };
                memo.insert(parent, (map.clone(), value));
            }
        }
    }

    // Reuse the slot unless it shadows a key or would capture a replacement.
    fn rename_binder(&mut self, var: Id, map: &Substitution) -> Result<Option<(Id, Substitution)>> {
        let mut rename = map.contains_key(&var);
        for &arg in map.values() {
            if rename {
                break;
            }
            rename = self.mentions(arg, var)?;
        }
        if !rename {
            return Ok(None);
        }
        let fresh = self.put(Node::Var)?;
        self.spend(map.len())?;
        let mut inner = (**map).clone();
        inner.insert(var, fresh);
        Ok(Some((fresh, Substitution::new(inner))))
    }

    fn rebuild_other(
        &mut self,
        id: Id,
        map: &Substitution,
        memo: &mut RewriteMemo,
        depth: usize,
    ) -> Result<Id> {
        let d = depth + 1;
        let v = match *self.get(id) {
            Node::Var
            | Node::Atom
            | Node::Parameter(_)
            | Node::Count(_)
            | Node::Literal(_)
            | Node::Natural(_)
            | Node::Position { .. }
            | Node::Word(..)
            | Node::Cast(..)
            | Node::Float32(_)
            | Node::Float64(_)
            | Node::Builtin(_) => {
                return Ok(id);
            }
            Node::Family(ref def) if def.expansion.is_some() => return Ok(id),
            Node::Family(ref def) => self.rebuild_family(def.clone(), map, d)?,
            Node::Constructor(family, index) => {
                let family = self.rebuild(family, map, memo, d)?;
                self.put(Node::Constructor(family, index))?
            }
            Node::Pi { .. }
            | Node::Row(..)
            | Node::Lam { .. }
            | Node::Record(..)
            | Node::Bound { .. }
            | Node::App(..)
            | Node::Max(..)
            | Node::Projection(..)
            | Node::Binary(..)
            | Node::Next { .. }
            | Node::Cases { .. } => unreachable!("handled by the operand stack"),
            Node::Sort(n) => {
                let n = self.rebuild(n, map, memo, d)?;
                self.put(Node::Sort(n))?
            }
        };
        memo.insert(id, (map.clone(), v));
        Ok(v)
    }

    // DECISION(2026-12-17): Remember input pairs before unfolding them. Why: shared operands can otherwise take exponential work.
    //   Nodes are immutable and acyclic. All pending comparisons must succeed,
    //   and a mismatch or error discards the set. Nested calls get a fresh set.
    pub fn equal(&mut self, a: Id, b: Id, depth: usize) -> Result<bool> {
        let mut pending = Vec::new();
        let mut seen = BTreeSet::new();
        struct Fields {
            left: Vec<Field>,
            right: Vec<Field>,
            positions: Vec<(usize, usize)>,
            receiver: Id,
            projections: BTreeMap<Symbol, Id>,
        }
        enum Task {
            Terms(Id, Id, usize),
            // Compare an optimized match arm with a full recursor branch
            // only after the family, subject and motive agree.
            Arms(Id, Id, usize),
            Fields(Box<Fields>, usize),
        }

        let mut next = Some(Task::Terms(a, b, depth));
        while let Some(task) = next {
            let (left, right, depth) = match task {
                Task::Terms(x, y, d) => (x, y, d),
                Task::Arms(plain, full, d) => {
                    let (Node::Cases { elim: l, .. }, Node::Cases { elim: r, .. }) =
                        (self.get(plain), self.get(full))
                    else {
                        unreachable!()
                    };
                    let family = l.family;
                    let pairs: Vec<_> =
                        l.arms.iter().copied().zip(r.arms.iter().copied()).collect();
                    let (head, _) = self.spine(family)?;
                    for (i, (u, v)) in pairs.into_iter().enumerate().rev() {
                        let arm = self.explicit_arm(head, i, u)?;
                        pending.push(Task::Terms(arm, v, d));
                    }
                    next = pending.pop();
                    continue;
                }
                Task::Fields(mut pair, d) => {
                    // Open only the next field, in the left declaration's
                    // order. A mismatch makes the remaining fields irrelevant.
                    let (i, j) = pair.positions.pop().unwrap();
                    let x = self.open_field(
                        &pair.left,
                        pair.receiver,
                        i,
                        d + 1,
                        &mut pair.projections,
                    )?;
                    let y = self.open_field(
                        &pair.right,
                        pair.receiver,
                        j,
                        d + 1,
                        &mut pair.projections,
                    )?;
                    if !pair.positions.is_empty() {
                        pending.push(Task::Fields(pair, d));
                    }
                    (x, y, d)
                }
            };
            self.step(depth)?;
            if left != right && seen.insert((left, right)) {
                let d = depth + 1;
                let left = self.force_arm(left, d)?;
                let right = self.force_arm(right, d)?;
                if let Some(indices) = self.indices
                    && let Some(same) = indices.compare(self, left, right)?
                {
                    if !same {
                        return Ok(false);
                    }
                    next = pending.pop();
                    continue;
                }
                let a = self.unfold_profile(left, d)?;
                let b = self.unfold_profile(right, d)?;
                // Count code unfolding against depth. Exposing a literal's
                // constructors is structural descent on the same worklist.
                let level = if (a, b) == (left, right) { depth } else { d };
                let (a, b) = self.constructor_forms(a, b)?;
                // Charge for indexing keys even if the first comparison fails.
                match (self.get(a), self.get(b)) {
                    (Node::Row(xs), Node::Row(ys)) if xs.len() == ys.len() => {
                        self.spend(xs.len())?
                    }
                    (Node::Record(xs), Node::Record(ys)) if xs.len() == ys.len() => {
                        self.spend(xs.len())?
                    }
                    (Node::Cases { elim: l, .. }, Node::Cases { elim: r, .. })
                        if l.arms.len() == r.arms.len() =>
                    {
                        self.spend(l.arms.len())?
                    }
                    _ => {}
                }
                match (self.get(a), self.get(b)) {
                    (Node::Lam { var: x, body: u }, Node::Lam { var: y, body: v }) => {
                        let (u, v) = self.open_bodies(*x, *u, *y, *v, d)?;
                        pending.push(Task::Terms(u, v, level));
                    }
                    // Known profile functions have lambda bodies, including after one
                    // argument. Open both at a fresh variable in case that argument is open.
                    (f, Node::Lam { .. }) | (Node::Lam { .. }, f)
                        if matches!(f, Node::Cast(..) | Node::Builtin(_))
                            || matches!(f, Node::App(head, _) if matches!(self.get(*head), Node::Builtin(_))) =>
                    {
                        let x = self.put(Node::Var)?;
                        let left = self.apply(a, x, d)?;
                        let right = self.apply(b, x, d)?;
                        pending.push(Task::Terms(left, right, level));
                    }
                    (Node::Bound { result: u, .. }, Node::Bound { result: v, .. })
                        if matches!(self.get(*u), Node::Bound { .. })
                            || matches!(self.get(*v), Node::Bound { .. }) =>
                    {
                        if !self.equal_bounds(a, b, d)? {
                            return Ok(false);
                        }
                    }
                    (
                        Node::Bound {
                            var: x,
                            domain: s,
                            result: u,
                        },
                        Node::Bound {
                            var: y,
                            domain: t,
                            result: v,
                        },
                    )
                    | (
                        Node::Pi {
                            var: x,
                            domain: s,
                            result: u,
                        },
                        Node::Pi {
                            var: y,
                            domain: t,
                            result: v,
                        },
                    ) => {
                        let domains = Task::Terms(*s, *t, level);
                        let (u, v) = self.open_bodies(*x, *u, *y, *v, d)?;
                        pending.push(Task::Terms(u, v, level));
                        pending.push(domains);
                    }
                    (Node::Max(..), Node::Max(..)) => {
                        if !self.fits(a, b, d)? || !self.fits(b, a, d)? {
                            return Ok(false);
                        }
                    }
                    (Node::App(u, x), Node::App(v, y)) => {
                        pending.push(Task::Terms(*x, *y, level));
                        pending.push(Task::Terms(*u, *v, level));
                    }
                    (Node::Next { prev: u, .. }, Node::Next { prev: v, .. }) => {
                        pending.push(Task::Terms(*u, *v, level))
                    }
                    (Node::Row(xs), Node::Row(ys)) => {
                        if xs.len() != ys.len() {
                            return Ok(false);
                        }
                        let keys: BTreeMap<_, _> =
                            ys.iter().enumerate().map(|(i, y)| (&y.name, i)).collect();
                        let dependent = xs
                            .iter()
                            .chain(ys)
                            .any(|f| !self.terms[f.ty].free.is_empty());
                        let mut positions = Vec::new();
                        for (i, x) in xs.iter().enumerate().rev() {
                            let Some(&j) = keys.get(&x.name) else {
                                return Ok(false);
                            };
                            if dependent {
                                positions.push((i, j));
                            } else {
                                pending.push(Task::Terms(x.ty, ys[j].ty, level));
                            }
                        }
                        if dependent {
                            let pair = Fields {
                                left: xs.clone(),
                                right: ys.clone(),
                                positions,
                                receiver: self.put(Node::Var)?,
                                projections: BTreeMap::new(),
                            };
                            pending.push(Task::Fields(Box::new(pair), level));
                        }
                    }
                    (Node::Record(xs), Node::Record(ys)) => {
                        if xs.len() != ys.len() {
                            return Ok(false);
                        }
                        let values: BTreeMap<_, _> = ys.iter().map(|(k, v)| (k, *v)).collect();
                        for (key, x) in xs.iter().rev() {
                            let Some(&y) = values.get(key) else {
                                return Ok(false);
                            };
                            pending.push(Task::Terms(*x, y, level));
                        }
                    }
                    (Node::Projection(u, x), Node::Projection(v, y)) => {
                        if x != y {
                            return Ok(false);
                        }
                        pending.push(Task::Terms(*u, *v, level));
                    }
                    (Node::Binary(p, u, x), Node::Binary(q, v, y)) => {
                        if p != q {
                            return Ok(false);
                        }
                        pending.push(Task::Terms(*x, *y, level));
                        pending.push(Task::Terms(*u, *v, level));
                    }
                    (
                        Node::Cases {
                            subject: x,
                            elim: l,
                        },
                        Node::Cases {
                            subject: y,
                            elim: r,
                        },
                    ) => {
                        if l.arms.len() != r.arms.len() {
                            return Ok(false);
                        }
                        if l.recursive != r.recursive {
                            let (plain, full) = if l.recursive { (b, a) } else { (a, b) };
                            pending.push(Task::Arms(plain, full, level));
                        } else {
                            for (&u, &v) in l.arms.iter().zip(&r.arms).rev() {
                                pending.push(Task::Terms(u, v, level));
                            }
                        }
                        pending.push(Task::Terms(l.motive, r.motive, level));
                        pending.push(Task::Terms(*x, *y, level));
                        pending.push(Task::Terms(l.family, r.family, level));
                    }
                    _ => {
                        if !self.equal_other(a, b, d)? {
                            return Ok(false);
                        }
                    }
                }
            }
            next = pending.pop();
        }
        Ok(true)
    }

    // Open both bodies with the same slot. Independent results need no
    // substitution, so repeated comparisons still see the original pair.
    fn open_bodies(
        &mut self,
        x: Id,
        mut u: Id,
        y: Id,
        mut v: Id,
        depth: usize,
    ) -> Result<(Id, Id)> {
        if x == y {
            return Ok((u, v));
        }
        let left_used = self.mentions(u, x)?;
        let right_used = self.mentions(v, y)?;
        if left_used || right_used {
            let fresh = self.put(Node::Var)?;
            if left_used {
                u = self.replace(u, x, fresh, depth)?;
            }
            if right_used {
                v = self.replace(v, y, fresh, depth)?;
            }
        }
        Ok((u, v))
    }

    fn equal_other(&mut self, a: Id, b: Id, d: usize) -> Result<bool> {
        use Node::*;
        match (self.get(a), self.get(b)) {
            (Literal(x), Literal(y)) => {
                let lengths = match (x, y) {
                    (crate::syntax::Literal::Text(x), crate::syntax::Literal::Text(y)) => {
                        (x.len(), y.len())
                    }
                    (crate::syntax::Literal::Bytes(x), crate::syntax::Literal::Bytes(y))
                    | (crate::syntax::Literal::CString(x), crate::syntax::Literal::CString(y)) => {
                        (x.len(), y.len())
                    }
                    (
                        crate::syntax::Literal::StoredBytes(x),
                        crate::syntax::Literal::StoredBytes(y),
                    ) => (x.len(), y.len()),
                    (crate::syntax::Literal::StoredBytes(x), crate::syntax::Literal::Bytes(y)) => {
                        (x.len(), y.len())
                    }
                    (crate::syntax::Literal::Bytes(x), crate::syntax::Literal::StoredBytes(y)) => {
                        (x.len(), y.len())
                    }
                    _ => (0, 0),
                };
                self.spend(if lengths.0 == lengths.1 { lengths.0 } else { 0 })?;
                let (Literal(x), Literal(y)) = (self.get(a), self.get(b)) else {
                    unreachable!()
                };
                return match (x, y) {
                    (
                        crate::syntax::Literal::StoredBytes(x),
                        crate::syntax::Literal::StoredBytes(y),
                    ) => x.equals_stored(y),
                    (crate::syntax::Literal::StoredBytes(x), crate::syntax::Literal::Bytes(y)) => {
                        x.equals_slice(y)
                    }
                    (crate::syntax::Literal::Bytes(x), crate::syntax::Literal::StoredBytes(y)) => {
                        y.equals_slice(x)
                    }
                    _ => Ok(x == y),
                };
            }
            (Literal(_), _) | (_, Literal(_)) => return Ok(false),
            _ => {}
        }
        Ok(match (self.get(a).clone(), self.get(b).clone()) {
            (Lam { .. }, Lam { .. })
            | (Pi { .. }, Pi { .. })
            | (Bound { .. }, Bound { .. })
            | (Row(..), Row(..))
            | (Record(..), Record(..))
            | (App(..), App(..))
            | (Max(..), Max(..))
            | (Next { .. }, Next { .. })
            | (Projection(..), Projection(..))
            | (Binary(..), Binary(..))
            | (Cases { .. }, Cases { .. }) => {
                unreachable!("handled by the comparison stack")
            }
            (Position { bound: a, index: i }, Position { bound: b, index: j }) => {
                self.equal(a, b, d)? && self.equal(i, j, d)?
            }
            (Natural(x), Natural(y)) | (Count(x), Count(y)) => {
                if let (Nat::Large(a), Nat::Large(b)) = (&x, &y) {
                    self.spend(a.bytes().len().min(b.bytes().len()))?;
                }
                x == y
            }
            (Family(x), Family(y)) => self.equal_families(&x, &y, d)?,
            (Constructor(p, i), Constructor(q, j)) => i == j && self.equal(p, q, d)?,
            (Word(t, x), Word(u, y)) => t == u && x == y,
            (Float32(x), Float32(y)) => x == y,
            (Float64(x), Float64(y)) => x == y,
            (Cast(x, u), Cast(y, v)) => x == y && u == v,
            (Builtin(x), Builtin(y)) => x == y,
            (Sort(x), Sort(y)) => self.equal(x, y, d)?,
            _ => false,
        })
    }

    fn equal_under(&mut self, x: Id, s: Id, y: Id, t: Id, d: usize) -> Result<bool> {
        let fresh = self.put(Node::Var)?;
        let a = self.replace(s, x, fresh, d)?;
        let b = self.replace(t, y, fresh, d)?;
        self.equal(a, b, d)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const ADD: WordOp = WordOp {
        kind: Op::Add,
        input: U32,
    };
    const SUB: WordOp = WordOp {
        kind: Op::Sub,
        input: U32,
    };

    #[test]
    fn comparing_large_literals_spends_steps_for_their_bytes() -> Result<()> {
        let mut kernel = Kernel::new(Limits::default())?;
        let left = kernel.put(Node::Literal(Literal::Bytes(alloc::vec![0; 64].into())))?;
        let right = kernel.put(Node::Literal(Literal::Bytes(alloc::vec![1; 64].into())))?;
        kernel.remaining = 32;
        assert_eq!(
            kernel.equal(left, right, 0).unwrap_err().kind,
            crate::ErrorKind::Limit
        );
        kernel.remaining = 128;
        assert!(!kernel.equal(left, right, 0)?);
        Ok(())
    }

    #[test]
    fn a_cloned_arena_can_grow_across_blocks_up_to_its_term_limit() -> Result<()> {
        let mut kernel = Kernel::new(Limits::default())?;
        let first = kernel.put(Node::Var)?;
        let edge = kernel.terms.len().next_multiple_of(BLOCK) + BLOCK;
        kernel.max_nodes = edge + 1;
        while kernel.terms.len() < edge - 1 {
            kernel.put(Node::Var)?;
        }
        let mut copy = kernel.clone();
        let last = copy.put(Node::Var)?;
        let pair = copy.put(Node::App(first, last))?;
        assert_eq!((last, pair), (edge - 1, edge));
        assert_eq!(copy.free_variables(pair)?, &[first, last]);
        assert_eq!(
            copy.put(Node::Var).unwrap_err().kind,
            crate::ErrorKind::Limit
        );
        assert_eq!(kernel.put(Node::Word(U32, 7))?, last);
        assert!(matches!(copy.get(last), Node::Var));
        assert!(kernel.free_variables(last)?.is_empty());
        Ok(())
    }

    #[test]
    fn successor_composition_agrees_with_substitution() -> Result<()> {
        let mut k = Kernel::new(Limits::default())?;
        let x = k.put(Node::Var)?;
        let y = k.put(Node::Var)?;
        let f = k.put(Node::Var)?;
        let fx = k.apply(f, x, 0)?;
        for (base, input) in [(x, x), (x, y), (x, fx), (fx, x), (y, x), (x, ZERO)] {
            let mut body = base;
            for _ in 0..8 {
                let lambda = k.put(Node::Lam { var: x, body })?;
                let mut arg = input;
                for _ in 0..8 {
                    let actual = k.apply(lambda, arg, 0)?;
                    let ordinary = k.replace(body, x, arg, 0)?;
                    assert!(k.equal(actual, ordinary, 0)?);
                    let (root, len) = k.open_successors(actual);
                    let mut cursor = actual;
                    for _ in 0..len {
                        let Node::Next { prev, .. } = *k.get(cursor) else {
                            panic!("successor count exceeds the chain");
                        };
                        cursor = prev;
                    }
                    assert_eq!(cursor, root);
                    assert!(!matches!(k.get(root), Node::Next { .. }));
                    arg = k.next(arg)?;
                }
                body = k.next(body)?;
            }
        }
        Ok(())
    }

    #[test]
    fn shared_word_comparisons_visit_each_pair_once_and_keep_operand_order() -> Result<()> {
        let mut k = Kernel::new(Limits::default())?;
        let x = k.put(Node::Var)?;
        let one = k.put(Node::Word(U32, 1))?;
        let mut a = k.binary(SUB, x, one)?;
        let mut b = k.binary(SUB, x, one)?;
        let mut c = k.binary(SUB, one, x)?;
        for _ in 0..10_000 {
            a = k.binary(ADD, a, a)?;
            b = k.binary(ADD, b, b)?;
            c = k.binary(ADD, c, c)?;
        }
        k.remaining = 20_003;
        assert!(k.equal(a, b, 0)?);
        assert_eq!(k.remaining, 0);
        k.remaining = 20_002;
        assert_eq!(k.equal(a, b, 0).unwrap_err().kind, crate::ErrorKind::Limit);
        k.remaining = 60_000;
        assert!(!k.equal(a, c, 0)?);
        let left = k.binary(ADD, a, a)?;
        let right = k.binary(ADD, b, c)?;
        assert!(!k.equal(left, right, 0)?);
        Ok(())
    }

    #[test]
    fn sharing_under_a_lambda_does_not_identify_a_free_operand() -> Result<()> {
        let mut k = Kernel::new(Limits::default())?;
        let x = k.put(Node::Var)?;
        let y = k.put(Node::Var)?;
        let left = k.binary(SUB, x, y)?;
        let right = k.binary(SUB, y, y)?;
        let f = k.put(Node::Lam { var: x, body: left })?;
        let g = k.put(Node::Lam {
            var: y,
            body: right,
        })?;
        assert!(!k.equal(f, g, 0)?);
        let bound = k.binary(SUB, x, x)?;
        let h = k.put(Node::Lam {
            var: x,
            body: bound,
        })?;
        assert!(k.equal(h, g, 0)?);
        Ok(())
    }

    #[test]
    fn shared_applications_are_compared_once_per_parent() -> Result<()> {
        let mut k = Kernel::new(Limits::default())?;
        let f = k.put(Node::Var)?;
        let x = k.put(Node::Var)?;
        let tower = |k: &mut Kernel| -> Result<Id> {
            let mut term = x;
            for _ in 0..18 {
                let applied = k.apply(f, term, 0)?;
                term = k.binary(ADD, applied, applied)?;
            }
            Ok(term)
        };
        let a = tower(&mut k)?;
        let b = tower(&mut k)?;
        k.remaining = 200;
        assert!(k.equal(a, b, 0)?);
        Ok(())
    }

    #[test]
    fn a_compact_predecessor_does_not_require_traversing_the_whole_number() -> Result<()> {
        let mut k = Kernel::new(Limits::default())?;
        let subject = k.natural(Nat::Small(u128::MAX))?;
        let field = k.put(Node::Var)?;
        let answer = k.put(Node::Var)?;
        let motive = k.put(Node::Lam {
            var: field,
            body: NAT,
        })?;
        for body in [field, answer] {
            let step = k.lambdas(&[(field, NAT), (answer, NAT)], body)?;
            let mut arms = alloc::vec![ZERO; 2];
            arms[NAT_SUCCESSOR] = step;
            let result = k.cases(
                subject,
                Box::new(Eliminator {
                    family: NAT,
                    motive,
                    arms,
                    recursive: true,
                }),
                0,
            );
            if body == field {
                assert!(
                    matches!(k.get(result?), Node::Natural(Nat::Small(n)) if *n == u128::MAX - 1)
                );
            } else {
                assert!(result.unwrap_err().message.contains("step limit"));
            }
        }
        Ok(())
    }

    #[test]
    fn repeated_arms_reuse_the_comparison_before_unfolding_gcd() -> Result<()> {
        let mut k = crate::Compiler::new().check(b"0.5")?.kernel;
        let gcd = k.gcd.unwrap().value;
        let x = k.put(Node::Var)?;
        let d = k.put(Node::Var)?;
        let test = k.put(Node::Var)?;
        let var = k.put(Node::Var)?;
        let motive = k.put(Node::Lam { var, body: NAT })?;
        let tower = |k: &mut Kernel| -> Result<Id> {
            let mut term = x;
            for _ in 0..11 {
                let call = k.specialize(gcd, &[term, d], 0)?;
                term = k.cases(
                    test,
                    Box::new(Eliminator {
                        family: BOOL,
                        motive,
                        arms: alloc::vec![call, call],
                        recursive: false,
                    }),
                    0,
                )?;
            }
            Ok(term)
        };
        let a = tower(&mut k)?;
        let b = tower(&mut k)?;
        k.remaining = 10_000;
        assert!(k.equal(a, b, 0)?);
        Ok(())
    }

    #[test]
    fn comparing_suspended_calls_still_charges_unfolding_depth() -> Result<()> {
        let mut k = crate::Compiler::new().check(b"0.5")?.kernel;
        let gcd = k.gcd.unwrap().value;
        let a = k.put(Node::Var)?;
        let b = k.put(Node::Var)?;
        let mut x = b;
        let mut y = b;
        for _ in 0..96 {
            x = k.specialize(gcd, &[a, x], 0)?;
            y = k.specialize(gcd, &[a, y], 0)?;
        }
        let error = k.equal(x, y, 0).unwrap_err();
        assert_eq!(error.kind, crate::ErrorKind::Limit);
        assert_eq!(error.message, "normalization depth limit exceeded");
        Ok(())
    }

    #[test]
    fn a_selected_field_is_already_in_the_new_context() -> Result<()> {
        let mut k = Kernel::new(Limits::default())?;
        let n = k.put(Node::Var)?;
        let x = k.put(Node::Var)?;
        let var = k.put(Node::Var)?;
        let motive = k.put(Node::Lam { var, body: NAT })?;
        let field = k.put(Node::Var)?;
        let identity = k.put(Node::Lam {
            var: field,
            body: field,
        })?;
        let mut arms = alloc::vec![x; 2];
        arms[NAT_SUCCESSOR] = identity;
        let term = k.cases(
            n,
            Box::new(Eliminator {
                family: NAT,
                motive,
                arms,
                recursive: false,
            }),
            0,
        )?;
        let successor = k.next(x)?;
        // S(k) returns the x introduced by n's replacement. Zero returns
        // the original free x. Only the second gets replaced by zero.
        for (subject, expected) in [(successor, x), (ZERO, ZERO)] {
            let map = BTreeMap::from([(n, subject), (x, ZERO)]);
            assert_eq!(k.rewrite(term, &map, 0)?, expected);
        }
        Ok(())
    }

    #[test]
    fn a_delayed_arm_keeps_the_substitution_scope_and_compares_by_value() -> Result<()> {
        let mut k = Kernel::new(Limits::default())?;
        let x = k.put(Node::Var)?;
        let y = k.put(Node::Var)?;
        let one = k.put(Node::Word(U32, 1))?;
        let arg = k.binary(ADD, y, one)?;
        let test = k.put(Node::Var)?;
        let inner = k.put(Node::Var)?;
        let var = k.put(Node::Var)?;
        let motive = k.put(Node::Lam { var, body: U32 })?;
        let choose = |k: &mut Kernel, subject, yes, no| {
            let mut arms = alloc::vec![no; 2];
            arms[bool_index(true)] = yes;
            k.cases(
                subject,
                Box::new(Eliminator {
                    family: BOOL,
                    motive,
                    arms,
                    recursive: false,
                }),
                0,
            )
        };
        let before = choose(&mut k, inner, x, one)?;
        let body = choose(&mut k, test, before, x)?;
        let delayed = k.replace(body, x, arg, 0)?;
        let after = choose(&mut k, inner, arg, one)?;
        let direct = choose(&mut k, test, after, arg)?;
        assert!(k.equal(delayed, direct, 0)?);
        assert!(!k.equal(delayed, body, 0)?);
        assert!(!k.mentions(delayed, x)?);
        assert!(k.mentions(delayed, y)?);

        // The emitter can replace an entire expression. The original inner
        // match no longer occurs after x has been replaced by y + 1.
        let unchanged = k.replace(delayed, before, one, 0)?;
        assert!(k.equal(unchanged, direct, 0)?);
        let changed = k.replace(delayed, arg, one, 0)?;
        let expected = choose(&mut k, inner, one, one)?;
        let expected = choose(&mut k, test, expected, one)?;
        assert!(k.equal(changed, expected, 0)?);

        let yes = k.put(Node::Constructor(BOOL, bool_index(true)))?;
        let no = k.put(Node::Constructor(BOOL, bool_index(false)))?;
        let both = BTreeMap::from([(test, yes), (inner, yes), (y, one)]);
        let two = k.binary(ADD, one, one)?;
        let selected = k.rewrite(delayed, &both, 0)?;
        assert!(k.equal(selected, two, 0)?);
        let outer = k.replace(delayed, test, yes, 0)?;
        assert_eq!(k.replace(outer, inner, no, 0)?, one);
        Ok(())
    }

    #[test]
    fn a_natural_substitution_must_drop_an_erased_dependency_in_an_open_arm() -> Result<()> {
        let mut k = Kernel::new(Limits::default())?;
        let n = k.put(Node::Var)?;
        let y = k.put(Node::Var)?;
        let flag = k.put(Node::Var)?;
        let var = k.put(Node::Var)?;
        let motive = k.put(Node::Lam { var, body: NAT })?;
        let successor = k.put(Node::Lam { var, body: y })?;
        let mut arms = alloc::vec![ZERO; 2];
        arms[NAT_SUCCESSOR] = successor;
        let inner = k.cases(
            n,
            Box::new(Eliminator {
                family: NAT,
                motive,
                arms,
                recursive: false,
            }),
            0,
        )?;
        let choose = |k: &mut Kernel, arm| {
            let mut arms = alloc::vec![ZERO; 2];
            arms[bool_index(true)] = arm;
            k.cases(
                flag,
                Box::new(Eliminator {
                    family: BOOL,
                    motive,
                    arms,
                    recursive: false,
                }),
                0,
            )
        };
        let outer = choose(&mut k, inner)?;
        let zero = k.replace(outer, n, ZERO, 0)?;
        assert_eq!(k.free_variables(zero)?, &[flag]);
        let one = k.next(ZERO)?;
        let other = k.replace(outer, n, one, 0)?;
        assert!(k.mentions(other, y)?);
        let yes = k.put(Node::Constructor(BOOL, bool_index(true)))?;
        assert_eq!(k.replace(other, flag, yes, 0)?, y);

        // Replacing S(n) itself takes precedence over replacing its argument.
        let succ = k.next(n)?;
        let outer = choose(&mut k, succ)?;
        let both = BTreeMap::from([(n, ZERO), (succ, ZERO)]);
        let changed = k.rewrite(outer, &both, 0)?;
        assert_eq!(k.replace(changed, flag, yes, 0)?, ZERO);
        Ok(())
    }

    #[test]
    fn nested_matches_share_rewritten_arms_and_skip_unselected_ones() -> Result<()> {
        let mut k = Kernel::new(Limits::default())?;
        let x = k.put(Node::Var)?;
        let y = k.put(Node::Var)?;
        let var = k.put(Node::Var)?;
        let motive = k.put(Node::Lam { var, body: NAT })?;
        let mut term = ZERO;
        for _ in 0..10_000 {
            term = k.cases(
                x,
                Box::new(Eliminator {
                    family: BOOL,
                    motive,
                    arms: alloc::vec![term, term],
                    recursive: false,
                }),
                0,
            )?;
        }
        let before = k.terms.len();
        let renamed = k.replace(term, x, y, 0)?;
        assert_eq!(k.terms.len(), before + 10_000);
        let yes = k.put(Node::Constructor(BOOL, bool_index(true)))?;
        // Visit each match and its subject, then the final zero.
        k.remaining = 20_001;
        assert_eq!(k.replace(renamed, y, yes, 0)?, ZERO);
        assert_eq!(k.remaining, 0);
        k.remaining = 20_000;
        let e = k.replace(renamed, y, yes, 0).unwrap_err();
        assert_eq!(e.message, "checking step limit exceeded");
        Ok(())
    }

    #[test]
    fn substitution_skips_a_closed_operand_and_charges_for_extra_keys() -> Result<()> {
        let mut k = Kernel::new(Limits::default())?;
        let x = k.put(Node::Var)?;
        let y = k.put(Node::Var)?;
        let one = k.natural(Nat::Small(1))?;
        let mut chain = one;
        for _ in 0..4096 {
            chain = k.put(Node::Record(alloc::vec![("child".into(), chain)]))?;
        }
        let pair = k.put(Node::Record(alloc::vec![
            ("first".into(), chain),
            ("second".into(), x)
        ]))?;
        let before = k.terms.len();
        let result = k.replace(pair, x, one, 0)?;
        assert_eq!(k.project(result, &"first".into())?, chain);
        assert_eq!(k.project(result, &"second".into())?, one);
        assert_eq!(k.terms.len(), before + 1);

        let map = BTreeMap::from([(x, one), (y, one)]);
        k.remaining = 2;
        assert_eq!(k.rewrite(chain, &map, 0)?, chain);
        assert_eq!(k.remaining, 0);
        k.remaining = 1;
        assert_eq!(
            k.rewrite(chain, &map, 0).unwrap_err().kind,
            crate::ErrorKind::Limit
        );
        Ok(())
    }

    #[test]
    fn a_closed_record_can_contain_a_whole_expression_to_replace() -> Result<()> {
        let mut k = Kernel::new(Limits::default())?;
        let x = k.put(Node::Var)?;
        let seven = k.natural(Nat::Small(7))?;
        let record = k.put(Node::Record(alloc::vec![("value".into(), seven)]))?;
        let map = BTreeMap::from([(x, ZERO), (seven, ZERO)]);
        let result = k.rewrite(record, &map, 0)?;
        assert_eq!(k.project(result, &"value".into())?, ZERO);
        Ok(())
    }

    #[test]
    fn shared_word_operands_charge_each_visit_and_reduce_once() -> Result<()> {
        let mut k = Kernel::new(Limits::default())?;
        let x = k.put(Node::Var)?;
        let one = k.put(Node::Word(U32, 1))?;
        let mut term = x;
        let count = 10_000;
        for _ in 0..count {
            term = k.binary(ADD, term, one)?;
        }
        let both = k.binary(ADD, term, term)?;
        let before = k.terms.len();
        let visits = 2 * count + 3; // Parent, two visits per add, x and a memo hit.
        k.remaining = visits;
        let result = k.replace(both, x, one, 0)?;
        assert!(matches!(k.get(result), Node::Word(U32, 20_002)));
        assert_eq!(k.terms.len(), before + count + 1);
        assert_eq!(k.remaining, 0);
        k.remaining = visits - 1;
        assert_eq!(
            k.replace(both, x, one, 0).unwrap_err().kind,
            crate::ErrorKind::Limit
        );
        Ok(())
    }

    #[test]
    fn a_mapped_operand_replaces_the_whole_expression_simultaneously() -> Result<()> {
        let mut k = Kernel::new(Limits::default())?;
        let x = k.put(Node::Var)?;
        let y = k.put(Node::Var)?;
        let sum = k.binary(ADD, x, y)?;
        let difference = k.binary(SUB, x, sum)?;
        let seven = k.put(Node::Word(U32, 7))?;
        let map = BTreeMap::from([(x, seven), (sum, x)]);
        let open = k.rewrite(difference, &map, 0)?;
        assert!(matches!(k.get(open), Node::Binary(SUB, a, b) if *a == seven && *b == x));
        let two = k.put(Node::Word(U32, 2))?;
        let closed = k.replace(open, x, two, 0)?;
        assert!(matches!(k.get(closed), Node::Word(U32, 5)));
        Ok(())
    }

    #[test]
    fn a_product_binds_in_its_result_and_keeps_replacements_free() -> Result<()> {
        let mut k = Kernel::new(Limits::default())?;
        let x = k.put(Node::Var)?;
        let y = k.put(Node::Var)?;
        let result = k.put(Node::App(x, y))?;
        let original = k.put(Node::Pi {
            var: y,
            domain: y,
            result,
        })?;
        // The domain's y is free. The y supplied in place of x must stay
        // free even though the result binds the same slot.
        let term = k.rewrite(original, &BTreeMap::from([(x, y), (y, NAT)]), 0)?;
        let z = k.put(Node::Var)?;
        let result = k.put(Node::App(y, z))?;
        let renamed = k.put(Node::Pi {
            var: z,
            domain: NAT,
            result,
        })?;
        let wrong_domain = k.put(Node::Pi {
            var: z,
            domain: BOOL,
            result,
        })?;
        let result = k.put(Node::App(z, z))?;
        let captured = k.put(Node::Pi {
            var: z,
            domain: NAT,
            result,
        })?;
        assert!(k.mentions(term, y)?);
        assert!(k.equal(term, renamed, 0)?);
        assert!(!k.equal(term, wrong_domain, 0)?);
        assert!(!k.equal(term, captured, 0)?);
        Ok(())
    }

    #[test]
    fn earlier_record_slots_shadow_substitutions_without_capturing_free_arguments() -> Result<()> {
        let mut k = Kernel::new(Limits::default())?;
        let x = k.put(Node::Var)?;
        let y = k.put(Node::Var)?;
        let z = k.put(Node::Var)?;
        let result = k.put(Node::App(x, y))?;
        let mut fields = alloc::vec![Field {
            name: "a".into(),
            var: y,
            ty: y
        }];
        fields.push(Field {
            name: "b".into(),
            var: z,
            ty: result,
        });
        let row = k.put(Node::Row(fields))?;
        let term = k.rewrite(row, &BTreeMap::from([(x, y), (y, NAT)]), 0)?;
        let Node::Row(fields) = k.get(term) else {
            panic!("expected a row")
        };
        assert_eq!(fields[0].ty, NAT);
        assert_ne!(fields[0].var, y);
        assert!(matches!(*k.get(fields[1].ty), Node::App(f, t) if f == y && t == fields[0].var));
        assert!(k.mentions(term, y)?);
        Ok(())
    }

    #[test]
    fn expression_replacements_survive_rows_and_products() -> Result<()> {
        let mut k = Kernel::new(Limits::default())?;
        let x = k.put(Node::Var)?;
        let y = k.put(Node::Var)?;
        let sum = k.binary(ADD, x, y)?;
        let arrow = k.put(Node::Pi {
            var: y,
            domain: NAT,
            result: sum,
        })?;
        let row = k.put(Node::Row(alloc::vec![Field {
            name: "f".into(),
            var: x,
            ty: arrow,
        }]))?;
        let result = k.replace(row, sum, ZERO, 0)?;
        let Node::Row(fields) = k.get(result) else {
            panic!("expected a row")
        };
        assert!(matches!(k.get(fields[0].ty), Node::Pi { result: ZERO, .. }));
        Ok(())
    }

    #[test]
    fn a_whole_expression_key_rewrites_a_shared_lambda_body() -> Result<()> {
        let mut k = Kernel::new(Limits::default())?;
        let f = k.put(Node::Var)?;
        let y = k.put(Node::Var)?;
        let z = k.put(Node::Var)?;
        let key = k.put(Node::App(f, y))?;
        let distinct = k.put(Node::App(f, y))?;
        let zero = k.put(Node::Word(U32, 0))?;
        let inside = k.put(Node::Lam { var: z, body: key })?;
        let record = k.put(Node::Record(alloc::vec![
            ("outside".into(), key),
            ("inside".into(), inside),
            ("distinct".into(), distinct),
        ]))?;
        let changed = k.replace(record, key, zero, 0)?;
        assert_eq!(k.project(changed, &"outside".into())?, zero);
        let inside = k.project(changed, &"inside".into())?;
        assert!(matches!(k.get(inside), Node::Lam { var, body } if *var == z && *body == zero));
        let distinct = k.project(changed, &"distinct".into())?;
        assert!(matches!(k.get(distinct), Node::App(g, arg) if *g == f && *arg == y));
        Ok(())
    }

    #[test]
    fn a_field_mismatch_precedes_opening_a_later_dependent_type() -> Result<()> {
        let mut k = Kernel::new(Limits::default())?;
        let mut row = |ty| -> Result<Id> {
            let a = k.put(Node::Var)?;
            let x = k.put(Node::Var)?;
            let item = k.put(Node::Var)?;
            let mut fields = alloc::vec![Field {
                name: "tag".into(),
                var: x,
                ty
            }];
            fields.push(Field {
                name: "A".into(),
                var: a,
                ty: TYPE,
            });
            fields.push(Field {
                name: "item".into(),
                var: item,
                ty: a,
            });
            k.put(Node::Row(fields))
        };
        let left = row(NAT)?;
        let right = row(BOOL)?;
        // There is room for a receiver but no projection.
        k.max_nodes = k.terms.len() + 1;
        assert!(!k.equal(left, right, 0)?);
        Ok(())
    }

    #[test]
    fn a_shared_subterm_under_a_binder_keeps_its_bound_variable() -> Result<()> {
        let mut k = Kernel::new(Limits::default())?;
        let y = k.put(Node::Var)?;
        let g = k.put(Node::Var)?;
        let shared = k.put(Node::App(g, y))?;
        let product = k.put(Node::Pi {
            var: y,
            domain: NAT,
            result: shared,
        })?;
        let pair = k.put(Node::Record(alloc::vec![
            ("outside".into(), shared),
            ("inside".into(), product),
        ]))?;
        let replaced = k.replace(pair, y, ZERO, 0)?;
        let outside = k.project(replaced, &"outside".into())?;
        let inside = k.project(replaced, &"inside".into())?;
        assert!(matches!(k.get(outside), Node::App(_, ZERO)));
        let Node::Pi { var, result, .. } = *k.get(inside) else {
            panic!("expected product")
        };
        assert!(matches!(k.get(result), Node::App(_, arg) if *arg == var));
        Ok(())
    }

    #[test]
    fn a_telescope_does_not_rescan_its_wide_result_at_each_binder() -> Result<()> {
        let mut k = Kernel::new(Limits {
            steps: 4096,
            ..Limits::default()
        })?;
        let x = k.put(Node::Var)?;
        let mut fields = alloc::vec![("value".into(), x)];
        for i in 1..=512 {
            fields.push((Symbol::Nat(Nat::Small(i)), k.natural(Nat::Small(i))?));
        }
        let mut term = k.put(Node::Record(fields))?;
        for _ in 0..60 {
            let var = k.put(Node::Var)?;
            term = k.put(Node::Lam { var, body: term })?;
        }
        let mut result = k.replace(term, x, ZERO, 0)?;
        for _ in 0..60 {
            let Node::Lam { body, .. } = *k.get(result) else {
                panic!("expected a lambda")
            };
            result = body;
        }
        assert_eq!(k.project(result, &"value".into())?, ZERO);
        Ok(())
    }

    // Build a one-constructor family and suspend a match on a variable.
    // The caller supplies the constructor by substitution, alongside any
    // other matches sharing the same arm body.
    fn open_match(
        k: &mut Kernel,
        ty: Id,
        branch: Id,
        fields: &[Id],
        map: &mut BTreeMap<Id, Id>,
    ) -> Result<Id> {
        let self_var = k.put(Node::Var)?;
        let signature = k.arrows(&alloc::vec![ty; fields.len()], self_var)?;
        let family = k.put(Node::Family(Box::new(FamilyDef {
            expansion: None,
            head_type: TYPE,
            self_var,
            parameters: 0,
            local_order: Box::default(),
            constructors: alloc::vec![("Make".into(), signature)],
        })))?;
        let constructor = k.put(Node::Constructor(family, 0))?;
        let subject = k.put(Node::Var)?;
        map.insert(subject, k.specialize(constructor, fields, 0)?);
        let var = k.put(Node::Var)?;
        let motive = k.put(Node::Lam { var, body: ty })?;
        k.cases(
            subject,
            Box::new(Eliminator {
                family,
                motive,
                arms: alloc::vec![branch],
                recursive: false,
            }),
            0,
        )
    }

    #[test]
    fn a_shared_arm_must_still_use_each_constructors_own_field() -> Result<()> {
        let mut k = Kernel::new(Limits::default())?;
        let x = k.put(Node::Var)?;
        let field = k.put(Node::Var)?;
        let body = k.binary(ADD, x, field)?;
        let branch = k.put(Node::Lam { var: field, body })?;
        let base = k.put(Node::Word(U32, 40))?;
        let mut map = BTreeMap::from([(x, base)]);
        let mut fields = Vec::new();
        for (i, n) in [1, 2, 1].into_iter().enumerate() {
            let arg = k.put(Node::Word(U32, n))?;
            let term = open_match(&mut k, U32, branch, &[arg], &mut map)?;
            fields.push((Symbol::Nat(Nat::Small(i as u128)), term));
        }
        let record = k.put(Node::Record(fields))?;
        let result = k.rewrite(record, &map, 0)?;
        for (i, expected) in [41, 42, 41].into_iter().enumerate() {
            let value = k.project(result, &Symbol::Nat(Nat::Small(i as u128)))?;
            assert!(matches!(k.get(value), Node::Word(U32, v) if *v == expected));
        }
        Ok(())
    }

    #[test]
    fn paired_lambdas_distinguish_shadowed_and_outer_variables() -> Result<()> {
        let mut k = Kernel::new(Limits::default())?;
        let a = k.put(Node::Var)?;
        let b = k.put(Node::Var)?;
        for (x, y) in [(a, b), (b, a)] {
            let shadow = k.lambdas(&[(x, NAT), (x, NAT)], x)?;
            let inner = k.lambdas(&[(x, NAT), (y, NAT)], y)?;
            let outer = k.lambdas(&[(x, NAT), (y, NAT)], x)?;
            assert!(k.equal(shadow, inner, 0)? && k.equal(inner, shadow, 0)?);
            assert!(!k.equal(shadow, outer, 0)? && !k.equal(outer, shadow, 0)?);
            let first = k.lambdas(&[(x, NAT), (y, NAT)], x)?;
            // The first field is free y. The second field binds a slot
            // with the same name. Substituting the latter must leave y free.
            for (branch, expected) in [(first, y), (shadow, ZERO)] {
                assert_eq!(k.apply_arguments(branch, &[y, ZERO], 0)?, expected);
                let mut map = BTreeMap::new();
                let term = open_match(&mut k, NAT, branch, &[y, ZERO], &mut map)?;
                assert_eq!(k.rewrite(term, &map, 0)?, expected);
            }
        }
        Ok(())
    }

    #[test]
    fn conversion_opens_both_sides_with_one_fresh_slot() -> Result<()> {
        let mut k = Kernel::new(Limits::default())?;
        let f = k.put(Node::Var)?;
        let x = k.put(Node::Var)?;
        let outer = k.put(Node::Lam { var: x, body: f })?;
        let inner = k.put(Node::Lam { var: x, body: x })?;
        let second = k.replace(outer, f, inner, 0)?;
        let a = k.put(Node::Var)?;
        let b = k.put(Node::Var)?;
        let binders = [(a, NAT), (b, NAT)];
        let first = k.lambdas(&binders, a)?;
        let last = k.lambdas(&binders, b)?;
        assert!(k.equal(second, last, 0)? && k.equal(last, second, 0)?);
        assert!(!k.equal(second, first, 0)? && !k.equal(first, second, 0)?);
        let one = k.natural(Nat::Small(1))?;
        assert_eq!(k.specialize(second, &[ZERO, one], 0)?, one);
        Ok(())
    }

    #[test]
    fn an_inner_binder_does_not_scope_over_its_domain() -> Result<()> {
        let mut k = Kernel::new(Limits::default())?;
        let x = k.put(Node::Var)?;
        let y = k.put(Node::Var)?;
        let body = k.put(Node::Lam { var: y, body: x })?;
        let product = k.put(Node::Pi {
            var: y,
            domain: y,
            result: y,
        })?;
        let fun = k.replace(body, x, product, 0)?;
        let result = k.apply(fun, NAT, 0)?;
        assert!(k.equal(result, product, 0)?);
        assert!(k.mentions(result, y)?);

        let level = k.max(x, y)?;
        let bound = k.bound(y, NAT, level)?;
        let changed = k.replace(bound, x, ZERO, 0)?;
        let expected = k.bound(y, NAT, y)?;
        assert!(k.equal(changed, expected, 0)?);
        Ok(())
    }

    #[test]
    fn a_substitution_cannot_capture_a_free_argument() -> Result<()> {
        let mut k = Kernel::new(Limits::default())?;
        let x = k.put(Node::Var)?;
        let y = k.put(Node::Var)?;
        let body = k.put(Node::App(x, y))?;
        let fun = k.put(Node::Lam { var: y, body })?;
        let result = k.replace(fun, x, y, 0)?;
        assert!(k.mentions(result, y)?);
        let call = k.apply(result, ZERO, 0)?;
        assert!(matches!(k.get(call), Node::App(f, ZERO) if *f == y));

        let level = k.max(x, y)?;
        let bound = k.bound(y, NAT, level)?;
        let open = k.replace(bound, x, y, 0)?;
        assert!(k.mentions(open, y)?);
        let closed = k.replace(open, y, ZERO, 0)?;
        let expected = k.bound(y, NAT, y)?;
        assert!(k.equal(closed, expected, 0)?);
        Ok(())
    }

    #[test]
    fn an_unchanged_open_application_keeps_its_identity_after_rewriting() -> Result<()> {
        let mut k = Kernel::new(Limits::default())?;
        let f = k.put(Node::Var)?;
        let x = k.put(Node::Var)?;
        let y = k.put(Node::Var)?;
        let unrelated_app = k.put(Node::App(f, f))?;
        let app = k.put(Node::App(f, x))?;
        assert_eq!(k.replace(app, unrelated_app, ZERO, 0)?, app);
        let unchanged = k.rewrite(app, &BTreeMap::from([(y, ZERO)]), 0)?;
        assert_eq!(unchanged, app);
        assert_eq!(k.replace(unchanged, app, ZERO, 0)?, ZERO);

        let changed = k.rewrite(app, &BTreeMap::from([(x, ZERO)]), 0)?;
        assert_ne!(changed, app);
        assert!(matches!(k.get(changed), Node::App(head, ZERO) if *head == f));

        let identity = k.put(Node::Lam { var: x, body: x })?;
        let redex = k.put(Node::App(identity, y))?;
        assert_eq!(k.rewrite(redex, &BTreeMap::from([(f, ZERO)]), 0)?, y);
        Ok(())
    }

    #[test]
    fn shared_lambda_bodies_respect_shadowing_in_a_simultaneous_substitution() -> Result<()> {
        let mut k = Kernel::new(Limits::default())?;
        let x = k.put(Node::Var)?;
        let y = k.put(Node::Var)?;
        let f = k.put(Node::Var)?;
        let body = k.put(Node::App(x, y))?;
        let inside = k.put(Node::Lam { var: y, body })?;
        let pair = k.put(Node::Record(alloc::vec![
            ("outside".into(), body),
            ("inside".into(), inside),
        ]))?;
        let result = k.rewrite(pair, &BTreeMap::from([(x, f), (y, ZERO)]), 0)?;
        let outside = k.project(result, &"outside".into())?;
        let inside = k.project(result, &"inside".into())?;
        assert!(matches!(k.get(outside), Node::App(g, ZERO) if *g == f));
        let one = k.natural(Nat::Small(1))?;
        let call = k.apply(inside, one, 0)?;
        assert!(matches!(k.get(call), Node::App(g, arg) if *g == f && *arg == one));
        Ok(())
    }

    #[test]
    fn accelerated_gcd_agrees_with_the_checked_recursor() -> Result<()> {
        let profile = crate::Compiler::new().check(b"0.5")?.kernel;
        let gcd = profile.gcd.unwrap().value;
        let grid = (0..=10).flat_map(|a| (0..=10).map(move |b| (a, b)));
        for (a, b) in grid.chain([(13, 8), (8, 13), (21, 13), (21, 1), (21, 2)]) {
            let mut k = profile.clone();
            let pair = [k.natural(Nat::Small(a))?, k.natural(Nat::Small(b))?];
            let fast = k.specialize(gcd, &pair, 0)?;
            k.gcd = None;
            let ordinary = k.specialize(gcd, &pair, 0)?;
            assert!(k.equal(fast, ordinary, 0)?, "{a}, {b}");
        }
        Ok(())
    }

    #[test]
    fn gcd_suspensions_convert_and_resume_after_substitution() -> Result<()> {
        let mut k = crate::Compiler::new().check(b"0.5")?.kernel;
        let gcd = k.gcd.unwrap().value;
        let a = k.put(Node::Var)?;
        let b = k.put(Node::Var)?;
        let successor = k.next(b)?;
        let partial = k.apply(gcd, a, 0)?;
        let suspended = k.apply(partial, b, 0)?;
        let duplicate = k.specialize(gcd, &[a, b], 0)?;
        let step = k.apply(partial, successor, 0)?;
        let profile = k.gcd.take();
        let slow = k.apply(gcd, a, 0)?;
        let original = k.apply(slow, b, 0)?;
        let slow_step = k.apply(slow, successor, 0)?;
        k.gcd = profile;
        assert!(k.equal(partial, slow, 0)?);
        assert!(k.equal(original, suspended, 0)?);
        assert!(k.equal(suspended, duplicate, 0)?);
        assert!(k.equal(step, slow_step, 0)?);
        let inputs = BTreeMap::from([
            (a, k.natural(Nat::Small(6))?),
            (b, k.natural(Nat::Small(3))?),
        ]);
        let result = k.rewrite(step, &inputs, 0)?;
        assert!(matches!(k.get(result), Node::Natural(Nat::Small(2))));
        let large = k.natural(Nat::Small(10u128.pow(34)))?;
        let small = k.natural(Nat::Small(15))?;
        let closed = k.rewrite(suspended, &BTreeMap::from([(a, small), (b, large)]), 0)?;
        assert!(matches!(k.get(closed), Node::Natural(Nat::Small(5))));
        let open = k.apply(gcd, large, 0)?;
        k.remaining = 1;
        assert_eq!(
            k.apply(open, small, 0).unwrap_err().kind,
            crate::ErrorKind::Limit
        );
        Ok(())
    }

    #[test]
    fn even_internal_records_need_distinct_keys() -> Result<()> {
        let mut k = Kernel::new(Limits::default())?;
        assert!(
            k.put(Node::Record(alloc::vec![
                ("a".into(), ZERO),
                ("a".into(), UNIT)
            ]))
            .is_err()
        );
        let var = k.put(Node::Var)?;
        let f = Field {
            name: "a".into(),
            var,
            ty: NAT,
        };
        assert!(k.put(Node::Row(alloc::vec![f.clone(), f])).is_err());
        assert!(
            k.put(Node::Row(alloc::vec![
                Field {
                    name: Symbol::Open(var),
                    var,
                    ty: NAT,
                },
                Field {
                    name: "a".into(),
                    var,
                    ty: NAT,
                },
            ]))
            .is_err()
        );
        assert!(
            k.put(Node::Record(alloc::vec![
                (Symbol::Open(var), ZERO),
                ("a".into(), UNIT),
            ]))
            .is_err()
        );
        Ok(())
    }
}
