// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
mod accessibility;
pub(crate) mod base;
mod block;
mod cases;
mod collections;
mod defaults;
mod family;
mod functions;
mod inference;
mod nominal;
mod numeral;
mod ownership;
pub(crate) mod replay;
pub(crate) use replay::digest;
mod resolver;
pub(crate) mod sites;
mod symbols;

use crate::{
    Checked, Compiler, Diagnostic, Lookup, PinnedSource, ProviderError, ProviderResult, Result,
    kernel::*, lexer, parser, syntax::*,
};
use alloc::{borrow::Cow, collections::BTreeMap, format, rc::Rc, string::String, vec::Vec};
use core::cell::OnceCell;

#[derive(Clone)]
enum Binder {
    Checked(Item, Option<Id>),
    Carried(Rc<ArmSlot>),
}

struct ArmSlot {
    value: Id,
    original_ty: Id,
    level: Option<Id>,
    indices: Rc<BTreeMap<Id, Id>>,
    earlier: Vec<usize>,
    checked: OnceCell<Item>,
}

#[derive(Clone, Default)]
struct Env {
    names: BTreeMap<Symbol, Item>,
    defaults: Vec<defaults::Registration>,
    lookup_indices: Vec<Rc<BTreeMap<Id, Id>>>,
    key_refinements: BTreeMap<Id, Symbol>,
    transported: BTreeMap<Id, Rc<ArmSlot>>,
    binders: Vec<Binder>,
    usage: Option<alloc::boxed::Box<ownership::Trace>>,
}

impl Env {
    fn known_binders(&self) -> impl DoubleEndedIterator<Item = &Item> {
        self.known_domains().map(|(item, _)| item)
    }

    // Source binders have a checked universe. Some internal binders, such
    // as constructor fields introduced by a pattern, only carry a type.
    fn known_domains(&self) -> impl DoubleEndedIterator<Item = (&Item, Option<Id>)> {
        self.binders.iter().filter_map(|b| match b {
            Binder::Checked(item, level) => Some((item, *level)),
            Binder::Carried(slot) => Some((slot.checked.get()?, slot.level)),
        })
    }

    // A later type may expose a binder whose name was discarded or shadowed.
    // Inference can use the slot's type without making its name visible.
    fn fresh_binder(&mut self, kernel: &mut Kernel, ty: Id, level: Option<Id>) -> Result<Id> {
        let value = kernel.put(Node::Var)?;
        self.binders
            .push(Binder::Checked(Item { value, ty }, level));
        Ok(value)
    }
}

struct Checker<'a> {
    compiler: &'a Compiler,
    kernel: &'a mut Kernel,
    profile: BTreeMap<Symbol, Item>,
    inputs: resolver::Inputs<'a>,
    recursion: Vec<functions::Recursion>,
    foundation: Option<Vec<(Symbol, Item)>>,
    core: Option<Item>,
    ownership: Option<Item>,
    contracts: BTreeMap<Id, ownership::Contract>,
    byte_vector: Option<collections::ByteVector>,
    coverage_library: Option<Item>,
    scalars: replay::ScalarProfile,
}

// Check domains in order, but keep the arguments together until we need
// the call's value. The type of the next argument needs only the product.
struct Application {
    head: Id,
    ty: Id,
    args: Vec<Id>,
}

impl Application {
    fn new(f: Item) -> Self {
        Self {
            head: f.value,
            ty: f.ty,
            args: Vec::new(),
        }
    }

    fn push(&mut self, c: &mut Checker<'_>, var: Id, result: Id, arg: Id) -> Result<()> {
        let k = &mut *c.kernel;
        let byte_len = match k.get(arg) {
            Node::Literal(Literal::Bytes(xs)) => Some(xs.len()),
            Node::Literal(Literal::StoredBytes(xs)) => Some(xs.len()),
            _ => None,
        };
        if let Some(bytes) = c.byte_vector
            && let Some(len) = byte_len
        {
            // This adapter computes the vector and its dependent length
            // together. Expose the actual function before testing its identity.
            self.head = k.apply_arguments(self.head, &self.args, 0)?;
            self.args.clear();
            if let Some(item) = bytes.evaluate(k, self.head, arg, len)? {
                *self = Self::new(item);
                return Ok(());
            }
        }
        self.ty = k.replace(result, var, arg, 0)?;
        self.args.push(arg);
        Ok(())
    }

    fn finish(self, k: &mut Kernel) -> Result<Item> {
        Ok(Item {
            value: k.apply_arguments(self.head, &self.args, 0)?,
            ty: self.ty,
        })
    }
}

pub(crate) enum Entry<'a> {
    Bytes(Cow<'a, [u8]>),
    Scanned {
        tokens: Vec<lexer::Token>,
        length: usize,
        digest: [u8; 32],
    },
}

pub(crate) type PinnedReadFn =
    fn(
        &str,
        u64,
        &mut [u8],
    ) -> core::result::Result<Option<core::num::NonZeroUsize>, ProviderError>;

impl Entry<'_> {
    fn len(&self) -> usize {
        match self {
            Self::Bytes(bytes) => bytes.len(),
            Self::Scanned { length, .. } => *length,
        }
    }
}

pub(crate) fn scan_entry(source: &mut dyn PinnedSource, limit: usize) -> Result<Entry<'static>> {
    let mut transcript = replay::Sha256::new();
    transcript.update(b"sigmal-interface-inputs-v3-tokens");
    let (tokens, length) = lexer::lex_stream(source, limit, |spelling| {
        transcript.update(&(spelling.len() as u64).to_be_bytes());
        transcript.update(spelling);
    })?;
    Ok(Entry::Scanned {
        tokens,
        length,
        digest: resolver::source_digest(transcript.finish()),
    })
}

pub(crate) fn check(
    compiler: &Compiler,
    source: Entry<'_>,
    entry_id: Option<&str>,
    mut provider: impl FnMut(Lookup<'_>, &mut dyn FnMut(&[u8]) -> ProviderResult) -> ProviderResult,
    mut read_unit: Option<
        impl FnMut(
            &str,
            u64,
            &mut [u8],
        ) -> core::result::Result<Option<core::num::NonZeroUsize>, ProviderError>,
    >,
    mut imports: impl FnMut(&[u8; 32], &mut dyn FnMut(&[u8]) -> ProviderResult) -> ProviderResult,
    proof: Option<&[u8]>,
) -> Result<Checked> {
    let source_len = source.len();
    if let Some(bytes) = proof.filter(|p| p.len() > compiler.limits.source_bytes) {
        return Err(replay::Role::Request(entry_id).error(
            bytes.len(),
            Diagnostic::limit("package byte limit exceeded"),
        ));
    }
    let mut kernel = Kernel::new(compiler.limits)?;
    let mut checker = Checker::new(compiler, &mut kernel);
    checker.inputs.provider = Some(&mut provider);
    if let Some(ref mut read_unit) = read_unit {
        checker.inputs.pinned_read = Some(read_unit);
    }
    checker.inputs.imports = Some(&mut imports);
    let mut result = checker.entry(source, entry_id)?;
    if let Some(bytes) = proof {
        result =
            checker.verify_package(result, source_len, replay::Role::Request(entry_id), bytes)?;
    }
    let mut snapshot = checker
        .inputs
        .root_snapshot
        .expect("checked entry has a snapshot");
    let mut dependency_snapshot = checker
        .inputs
        .root_dependencies
        .expect("checked entry has dependency evidence");
    if let Some(bytes) = proof {
        let mut transcript = b"sigmal-interface-request-v1".to_vec();
        transcript.extend_from_slice(&snapshot);
        transcript.extend_from_slice(&replay::digest(bytes));
        snapshot = replay::digest(&transcript);
        let mut dependencies = b"sigmal-interface-request-v1".to_vec();
        dependencies.extend_from_slice(&dependency_snapshot);
        dependencies.extend_from_slice(&replay::digest(bytes));
        dependency_snapshot = replay::digest(&dependencies);
    }
    let mut limits = compiler.limits;
    limits.resolver_bytes = checker.inputs.remaining;
    let sites = core::mem::take(&mut checker.inputs.sites);
    let portable_digests = core::mem::take(&mut checker.inputs.portable_digests);
    let direct_sites = core::mem::take(&mut checker.inputs.direct_sites);
    let path_dependent_sites = core::mem::take(&mut checker.inputs.path_dependent_sites);
    let named_chains = core::mem::take(&mut checker.inputs.named_chains);
    let owner_items = core::mem::take(&mut checker.inputs.owner_items);
    let has_contracts = checker
        .inputs
        .root_contracts
        .expect("checked entry has contract evidence");
    let package_evidence = proof.is_some()
        || checker
            .inputs
            .root_package_evidence
            .expect("checked entry has package evidence status");
    Ok(Checked {
        kernel,
        result,
        limits,
        snapshot,
        dependency_snapshot,
        sites,
        portable_digests,
        direct_sites,
        path_dependent_sites,
        named_chains,
        owner_items,
        root_id: entry_id.map(String::from),
        has_contracts,
        package_evidence,
    })
}

// Unwrap a nominal record once, even when a host selects several fields.
// The kernel carries the remaining budget and the checked family identities.
pub(crate) fn export_record(kernel: &mut Kernel, value: Item) -> Result<(Id, Vec<Field>)> {
    let obj = Checker::new(&Compiler::new(), kernel).payload(value)?;
    let Node::Row(row) = kernel.get(obj.ty) else {
        return Err(Diagnostic::unsupported(
            "field exports require a record result",
        ));
    };
    Ok((obj.value, row.clone()))
}

pub(crate) fn import_record(kernel: &mut Kernel, ty: Id, payload: Item) -> Result<Option<Id>> {
    let Some((head, args)) = Checker::new(&Compiler::new(), kernel).wrapper(ty)? else {
        return Ok(None);
    };
    if !kernel.equal(args[1], payload.ty, 0)? {
        return Ok(None);
    }
    let wrap = kernel.constructor(head, 0, &args)?;
    Ok(Some(kernel.apply(wrap.value, payload.value, 0)?))
}

// DECISION(2026-12-26): Recheck the fixed converter lazily for replayed code. Why: a proof package cannot supply its own trusted conversion reference.
pub(crate) fn word_nat_u64(kernel: &mut Kernel) -> Result<Id> {
    if let Some(conversion) = kernel.word_nat_u64 {
        return Ok(conversion);
    }
    let previous_distance = kernel.distance_step;
    let result = kernel.with_standard_profile(|kernel| {
        let compiler = Compiler::new();
        let mut checker = Checker::new(&compiler, kernel);
        let core = if let Some(indices) = checker.kernel.indices {
            let int = checker.ensure_numbers()?.0;
            let ty = |value| Item { value, ty: TYPE };
            checker.record(alloc::vec![
                ("Bool".into(), ty(BOOL)),
                ("Result".into(), indices.result),
                ("Nat".into(), ty(NAT)),
                ("Int".into(), ty(int)),
            ])?
        } else {
            checker.standard_core()?
        };
        let mut env = Env::default();
        env.names.insert("core".into(), core);
        checker.standard_converter(&mut env)?;
        checker
            .kernel
            .word_nat_u64
            .ok_or_else(|| Diagnostic::unsupported("standard U64-to-Nat conversion is unavailable"))
    });
    if previous_distance.is_some() {
        kernel.distance_step = previous_distance;
    }
    result
}

// A portable package may contain ByteString without loading .std.core. Rebuild
// the fixed conversion in this arena before lowering a caller's raw bytes.
pub(crate) fn byte_string_words(kernel: &mut Kernel) -> Result<Id> {
    if let Some(words) = kernel
        .sequences
        .as_ref()
        .and_then(|profile| profile.byte_words)
    {
        return Ok(words);
    }
    let previous_distance = kernel.distance_step;
    let result = kernel.with_standard_profile(|kernel| {
        let compiler = Compiler::new();
        let mut checker = Checker::new(&compiler, kernel);
        checker.standard_core()?;
        checker
            .kernel
            .sequences
            .as_ref()
            .and_then(|profile| profile.byte_words)
            .ok_or_else(|| {
                Diagnostic::unsupported("standard bytes.toList conversion is unavailable")
            })
    });
    if previous_distance.is_some() {
        kernel.distance_step = previous_distance;
    }
    result
}

impl<'a> Checker<'a> {
    fn new(compiler: &'a Compiler, kernel: &'a mut Kernel) -> Self {
        Self {
            compiler,
            kernel,
            profile: BTreeMap::new(),
            inputs: resolver::Inputs::default(),
            recursion: Vec::new(),
            foundation: None,
            core: None,
            ownership: None,
            contracts: BTreeMap::new(),
            byte_vector: None,
            coverage_library: None,
            scalars: replay::ScalarProfile::default(),
        }
    }

    fn unit(&mut self, input: Cow<'_, [u8]>, origin: Origin, depth: usize) -> Result<Item> {
        let source = input.as_ref();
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
        let tokens = lexer::lex(source)?;
        // DECISION(2026-12-29): Hash only entry and named units. Why: standard profiles can run with no snapshot or inside a caller's snapshot. Rejected: hashing every unit (a profile panicked or replaced the caller's transcript).
        if !matches!(origin, Origin::Profile) {
            self.inputs.source_tokens(source.as_bytes(), &tokens);
        }
        let body = parser::parse_unit_tokens(tokens, origin)?;
        // The syntax owns its text. Release a fetched unit before checking
        // its imports so a dependency chain can reuse the same buffer space.
        drop(input);
        self.term(&body, &mut Env::default(), None, depth)
    }

    fn unit_scanned(
        &mut self,
        tokens: Vec<lexer::Token>,
        origin: Origin,
        digest: [u8; 32],
        depth: usize,
    ) -> Result<Item> {
        self.inputs.source_digest(digest);
        let body = parser::parse_unit_tokens(tokens, origin)?;
        self.term(&body, &mut Env::default(), None, depth)
    }

    fn unit_entry(&mut self, entry: Entry<'_>, origin: Origin, depth: usize) -> Result<Item> {
        match entry {
            Entry::Bytes(bytes) => self.unit(bytes, origin, depth),
            Entry::Scanned { tokens, digest, .. } => {
                self.unit_scanned(tokens, origin, digest, depth)
            }
        }
    }

    // The prelude and the full .std.core record share the same carriers.
    fn foundation(&mut self) -> Result<&[(Symbol, Item)]> {
        if self.foundation.is_none() {
            let (int, rat) = self.ensure_numbers()?;
            let sym = self.kernel.key_profile()?.sym;
            let profile = self.sequence_profile()?;
            let mut fields = Vec::new();
            for (name, value) in [
                ("Nat", NAT),
                ("Int", int),
                ("Rat", rat),
                ("Unit", UNIT_TYPE),
                ("Bool", BOOL),
                ("Sym", sym),
                ("Text", profile.text),
                ("ByteString", profile.byte_string),
                ("CString", profile.c_string),
            ] {
                fields.push((name.into(), Item { value, ty: TYPE }));
            }
            fields.push((
                "unit".into(),
                Item {
                    value: UNIT,
                    ty: UNIT_TYPE,
                },
            ));
            fields.extend(
                self.symbol_adapters()?
                    .functions()
                    .map(|(name, item)| (name.into(), item)),
            );
            let mut exports = Env::default();
            for (name, item) in &fields {
                bind_field(&mut exports, name, *item);
            }
            let prelude = parser::parse(include_str!("check/prelude.sigmal"))
                .and_then(|source| self.term(&source, &mut exports, None, 0))
                .map_err(numeral::profile_error)?;
            fields.push(("prelude".into(), prelude));
            let gcd = self.kernel.gcd.expect("checked numeric profile");
            fields.push(("gcd".into(), gcd));
            self.foundation = Some(fields);
        }
        Ok(self.foundation.as_deref().unwrap())
    }

    // Both standard areas use the same Result family, regardless of which
    // projection a client reads first.
    fn standard_core(&mut self) -> Result<Item> {
        if let Some(core) = self.core {
            return Ok(core);
        }
        let mut fields = self.foundation()?.to_vec();
        let (acc, rec) = self.accessibility().map_err(numeral::profile_error)?;
        fields.push(("Acc".into(), acc));
        fields.push(("wfRec".into(), rec));
        self.collections(&mut fields)
            .map_err(numeral::profile_error)?;
        let core = self.record(fields)?;
        self.core = Some(core);
        Ok(core)
    }

    fn root(&mut self, key: Symbol, depth: usize) -> Result<Item> {
        if let Some(&v) = self.profile.get(&key) {
            return Ok(v);
        }
        let value = match &key {
            Symbol::Text(name) if name == "machine" => self.machine()?,
            Symbol::Text(name) if name == "std" => {
                let core = self.standard_core()?;
                let mut env = Env::default();
                env.names.insert("core".into(), core);
                let bits = self.bit_operations(core).map_err(numeral::profile_error)?;
                env.names.insert("bits".into(), bits);
                self.standard_converter(&mut env)?;
                let low = parser::parse(include_str!(
                    "../../book/src/examples/fixed-arithmetic.sigmal"
                ))
                .and_then(|source| self.term(&source, &mut env, None, 0))
                .map_err(numeral::profile_error)?;
                let ownership = self.standard_ownership()?;
                self.record(alloc::vec![
                    ("core".into(), core),
                    ("low".into(), low),
                    ("ownership".into(), ownership)
                ])?
            }
            _ => return self.dependency(&key, depth),
        };
        self.profile.insert(key, value);
        Ok(value)
    }

    fn standard_converter(&mut self, env: &mut Env) -> Result<()> {
        let lib = self.coverage_library()?;
        env.names
            .insert("distance".into(), self.field(lib, &"distance".into())?);
        let convert = parser::parse(include_str!(
            "../../book/src/examples/integer-conversions.sigmal"
        ))
        .and_then(|source| self.term(&source, env, None, 0))
        .map_err(numeral::profile_error)?;
        let u64_conversions = self.field(convert, &"u64".into())?;
        let from_word = self.field(u64_conversions, &"nat".into())?;
        self.kernel.word_nat_u64 = Some(from_word.value);
        env.names.insert("convert".into(), convert);
        Ok(())
    }

    fn machine(&mut self) -> Result<Item> {
        let k = &mut self.kernel;
        let mut fields = Vec::new();
        for (name, value) in [
            ("Bytes", BYTES),
            ("M", MEMORY),
            ("foldBytes", FOLD_BYTES),
            ("Float32", FLOAT32),
            ("Float64", FLOAT64),
        ] {
            let ty = k.primitive_type(value)?;
            fields.push((name.into(), Item { value, ty }));
        }
        for (name, source, dest) in replay::casts(k) {
            fields.push((name.into(), replay::cast(k, source, dest)?));
        }
        for input in [U8, U16, U32, U64, I8, I16, I32, I64] {
            let word = word_type(input).unwrap();
            fields.push((
                word.name.into(),
                Item {
                    value: input,
                    ty: TYPE,
                },
            ));
            let arithmetic = k.arrows(&[input, input], input)?;
            let comparison = k.arrows(&[input, input], BOOL)?;
            for kind in Op::ALL {
                let (name, suffix) = kind.spelling(word.name);
                let op = WordOp { kind, input };
                let value = k.put(Node::Builtin(op))?;
                let ty = if op.result() == BOOL {
                    comparison
                } else {
                    arithmetic
                };
                fields.push((Symbol::Text(format!("{name}{suffix}")), Item { value, ty }));
            }
        }
        self.record(fields)
    }

    fn record(&mut self, fields: Vec<(Symbol, Item)>) -> Result<Item> {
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
        // DECISION(2026-12-28): Check types outside an enclosing ownership trace. Why: type expressions are pure and may publish their own local contracts.
        let usage = env.usage.take();
        let checked = self.term(expr, env, None, depth);
        env.usage = usage;
        let t = checked?;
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
        self.named_term(e, env, expected, depth, None)
    }

    fn source_step(&mut self, depth: usize) -> Result<()> {
        if depth >= 32 {
            return Err(Diagnostic::limit("source checking depth limit exceeded"));
        }
        self.kernel.step(depth)
    }

    fn named_term(
        &mut self,
        e: &Expr,
        env: &mut Env,
        expected: Option<Id>,
        depth: usize,
        name: Option<&Symbol>,
    ) -> Result<Item> {
        // A root lookup continues the current traversal, even across units.
        self.source_step(depth)?;
        let item = if matches!(functions::body_of(e).kind, Form::Enum(..)) {
            self.inductive(name, e, env, expected, depth + 1)
        } else {
            self.infer(e, env, expected, depth + 1, name)
        }
        .map_err(|err| err.at(&e.span))?;
        if let Some(trace) = &env.usage {
            trace.checked(e, item, self.kernel);
        }
        match expected {
            Some(ty) => self.expect_type(e, item, ty),
            None => Ok(item),
        }
    }

    fn expect_type(&mut self, e: &Expr, item: Item, ty: Id) -> Result<Item> {
        if !self.kernel.equal(item.ty, ty, 0)? {
            return Err(Diagnostic::new(
                e.span.clone(),
                "expression does not have the expected type",
            ));
        }
        Ok(Item { ty, ..item })
    }

    fn infer(
        &mut self,
        e: &Expr,
        env: &mut Env,
        expected: Option<Id>,
        d: usize,
        binding: Option<&Symbol>,
    ) -> Result<Item> {
        match &e.kind {
            Form::Local(site) if binding.is_some() => Ok(Item {
                value: self.local_symbol(site)?,
                ty: self.kernel.key_profile()?.sym,
            }),
            Form::Local(_) => Err(Diagnostic::new(
                e.span.clone(),
                "a local symbol needs a named definition or a nominal type",
            )),
            Form::Literal(literal) => Ok(Item {
                value: self.kernel.put(Node::Literal(literal.clone()))?,
                ty: self.sequence_profile()?.literal_type(literal),
            }),
            Form::Hole => Err(Diagnostic::new(
                e.span.clone(),
                "'_' needs an argument position",
            )),
            Form::Var(key) => {
                let item = self.lexical(key, env, d)?;
                if let Some(index) = self.recursive_marker(item) {
                    return self.recursive_call(index, e, env, expected, d);
                }
                self.local_at(env, item, expected)
            }
            Form::Root(key) => {
                let symbol = self.key(key, env, d)?;
                self.root(symbol, d).map_err(|err| err.at(&key.span))
            }
            Form::Number(text) => self.number(text, expected),
            Form::Ascribe(value, annotation) => {
                let ty = self.type_of(annotation, env, d)?.0;
                self.named_term(value, env, Some(ty), d, binding)
            }
            Form::Sort(level) => {
                let n = self.term(level, env, Some(NAT), d)?.value;
                let next = self.kernel.next(n)?;
                Ok(Item {
                    value: self.kernel.put(Node::Sort(n))?,
                    ty: self.kernel.put(Node::Sort(next))?,
                })
            }
            Form::Lambda(..) => self.lambda(binding, e, env, d),
            Form::Decrease(..) => unreachable!("only a lambda body can have a decrease clause"),
            Form::Pi(..) => self.product(e, env, d),
            Form::Apply(..) if !self.recursion.is_empty() || inference::has_hole(e) => {
                self.inferred_call(e, env, expected, d, None)
            }
            Form::Apply(..) => self.application(e, env, d),
            Form::Project(base, key) => {
                // Checking a pure library need not load the machine library.
                if let Form::Root(std) = &base.kind
                    && matches!(&std.name, Identity::Text(s) if s == "std")
                    && let Identity::Text(name) = &key.name
                {
                    match name.as_str() {
                        "core" => return self.standard_core().map_err(|e| e.at(&std.span)),
                        "ownership" => {
                            return self.standard_ownership().map_err(|e| e.at(&std.span));
                        }
                        _ => {}
                    }
                }
                if let Identity::Text(name) = &key.name
                    && let Form::Project(root, core) = &base.kind
                    && matches!(&core.name, Identity::Text(s) if s == "core")
                    && let Form::Root(std) = &root.kind
                    && matches!(&std.name, Identity::Text(s) if s == "std")
                    && let Some((_, item)) = self
                        .foundation()
                        .map_err(|e| e.at(&std.span))?
                        .iter()
                        .find(|(k, _)| matches!(k, Symbol::Text(s) if s == name))
                {
                    return Ok(*item);
                }
                let obj = self.term(base, env, None, d)?;
                let name = self.key_with_open(key, env, d, true)?;
                let item = self.field(obj, &name).map_err(|err| err.at(&key.span))?;
                if let Some(trace) = &env.usage {
                    trace.label(key, &name);
                }
                self.local_at(env, item, expected)
            }
            Form::Block(..) => self.block(e, env, expected, d),
            Form::Enum(..) | Form::ImplicitResult => Err(Diagnostic::new(
                e.span.clone(),
                "unexpected constructor result",
            )),
            Form::Match(..) => self.cases(e, env, expected, d, None).map(|(item, _)| item),
            Form::Row(identity, fields) => {
                let brand = identity
                    .as_ref()
                    .map(|b| self.identity(b, env, d))
                    .transpose()?;
                let mut scope = env.clone();
                let mut row = Vec::new();
                let mut levels = Vec::new();
                let mut seen = alloc::collections::BTreeSet::new();
                for (key, a) in fields {
                    let name = self.field_key(key, &mut scope, d, &mut seen, fields.len() == 1)?;
                    let (ty, level) = self.type_of(a, &mut scope, d)?;
                    let var = scope.fresh_binder(self.kernel, ty, Some(level))?;
                    bind_field(&mut scope, &name, Item { value: var, ty });
                    row.push(Field { name, var, ty });
                    levels.push(level);
                }
                let level = self.kernel.record_level(&row, &levels)?;
                let payload = self.kernel.put(Node::Row(row))?;
                let ty = self.kernel.put(Node::Sort(level))?;
                let value = match brand {
                    Some(key) => {
                        let wrapper = self.kernel.record_wrapper(ty)?;
                        self.kernel.specialize(wrapper, &[key, payload], 0)?
                    }
                    None => payload,
                };
                Ok(Item { value, ty })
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
                if let Some(ty) = expected
                    && let Some((head, args)) = self.wrapper(ty)?
                {
                    let payload = self.literal(fields, env, Some(args[1]), d)?;
                    let wrap = self.kernel.constructor(head, 0, &args)?;
                    return Ok(Item {
                        value: self.kernel.apply(wrap.value, payload.value, 0)?,
                        ty,
                    });
                }
                self.literal(fields, env, expected, d)
            }
        }
    }

    fn field(&mut self, obj: Item, key: &Symbol) -> Result<Item> {
        if let Some(ctor) = self.qualified_constructor(obj, key)? {
            return Ok(ctor);
        }
        let obj = self.payload(obj)?;
        let Node::Row(row) = self.kernel.get(obj.ty).clone() else {
            return Err(Diagnostic::new(0..0, "projection requires a record"));
        };
        let ty = self.kernel.field_type(&row, obj.value, key, 0)?;
        Ok(Item {
            ty,
            value: self.kernel.project(obj.value, key)?,
        })
    }

    fn application(&mut self, e: &Expr, env: &mut Env, d: usize) -> Result<Item> {
        let (head, args) = functions::split_call(e);
        // The caller already charged the outermost application.
        self.kernel.spend(args.len() - 1)?;
        let mut f = Application::new(self.term(head, env, None, d)?);
        for (operator, operand) in args {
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
            let x = self.argument(operand, env, domain, d)?.value;
            f.push(self, var, result, x)?;
        }
        f.finish(self.kernel)
    }

    fn field_key(
        &mut self,
        key: &Key,
        scope: &mut Env,
        depth: usize,
        seen: &mut alloc::collections::BTreeSet<Symbol>,
        open: bool,
    ) -> Result<Symbol> {
        if seen.len() >= 256 {
            return Err(Diagnostic::limit("record field limit exceeded"));
        }
        let name = self.key_with_open(key, scope, depth, open)?;
        if !seen.insert(name.clone()) {
            return Err(Diagnostic::new(key.span.clone(), "duplicate record key"));
        }
        if let Some(trace) = &scope.usage {
            trace.label(key, &name);
        }
        Ok(name)
    }

    fn literal(
        &mut self,
        fields: &[(Key, Expr)],
        env: &Env,
        expected: Option<Id>,
        d: usize,
    ) -> Result<Item> {
        let result = self.check_literal(fields, env, expected, d);
        if let Err(e) = &result
            && e.kind == crate::ErrorKind::Invalid
            && e.unit.is_none()
            && expected.is_some()
            && fields.len() > 1
            && !env.transported.is_empty()
            && let Some(scope) = self.projected_scope(fields, env)?
        {
            match self.check_literal(fields, &scope, expected, d) {
                Err(e) if e.kind == crate::ErrorKind::Invalid => (),
                other => return other,
            }
        }
        result
    }

    fn check_literal(
        &mut self,
        fields: &[(Key, Expr)],
        env: &Env,
        expected: Option<Id>,
        d: usize,
    ) -> Result<Item> {
        let mut seen = alloc::collections::BTreeSet::new();
        let Some(ty) = expected else {
            let mut scope = env.clone();
            let mut values = Vec::with_capacity(fields.len());
            for (key, expr) in fields {
                let name = self.field_key(key, &mut scope, d, &mut seen, fields.len() == 1)?;
                let item = self.term(expr, &mut scope, None, d)?;
                bind_initializer(&mut scope, &name, item, expr);
                values.push((name, item));
            }
            return self.record(values);
        };
        let Node::Row(row) = self.kernel.get(ty) else {
            return Err(Diagnostic::new(0..0, "expected a record type"));
        };
        if row.len() != fields.len() {
            return Err(Diagnostic::new(0..0, "record has the wrong field set"));
        }
        let row = row.clone();
        let by_key: BTreeMap<_, _> = row.iter().map(|f| (&f.name, f)).collect();
        let mut ordered = Vec::with_capacity(fields.len());
        let mut known = BTreeMap::new();
        let mut checked = BTreeMap::new();
        let mut unavailable = BTreeMap::new();
        let mut blocked = false;
        let mut partial = env.clone();
        let last_label = fields
            .iter()
            .rposition(|(key, _)| matches!(key.name, Identity::Computed(_)));
        for (i, (key, expr)) in fields.iter().enumerate() {
            let name = self.field_key(key, &mut partial, d, &mut seen, fields.len() == 1)?;
            let Some(&field) = by_key.get(&name) else {
                return Err(Diagnostic::new(
                    key.span.clone(),
                    format!("unexpected field {name}"),
                ));
            };
            ordered.push((field, expr));
            // Until source order diverges from declaration order, all
            // dependencies are available. Rename outstanding slots to test
            // whether a reordered field still depends on any of them.
            if unavailable.is_empty() && row[i].var != field.var {
                for later in &row[i..] {
                    unavailable.insert(later.var, self.kernel.put(Node::Var)?);
                }
            }
            let expected = self.kernel.rewrite(field.ty, &known, 0)?;
            let ready = if unavailable.is_empty() {
                true
            } else {
                let renamed = self.kernel.rewrite(expected, &unavailable, 0)?;
                self.kernel.equal(renamed, expected, 0)?
            };
            // A later type-producing call may share a hole with an earlier
            // initializer. Give the earlier call the first chance to fill it.
            let mut defer = false;
            if ready && blocked && inference::field_call(expr) {
                for (prior, _) in &ordered[..i] {
                    if !known.contains_key(&prior.var)
                        && self.kernel.mentions(prior.ty, field.var)?
                    {
                        defer = true;
                        break;
                    }
                }
            }
            if ready && !defer {
                // A name may depend on a deferred field. Once it resolves,
                // a mismatch is final, even if the name was computed.
                let lookup = blocked && matches!(expr.kind, Form::Var(_));
                match self.term(expr, &mut partial, (!lookup).then_some(expected), d) {
                    Ok(mut item) => {
                        if lookup {
                            let found = self.local_at(&partial, item, Some(expected))?;
                            item = self.expect_type(expr, found, expected)?;
                        }
                        unavailable.remove(&field.var);
                        known.insert(field.var, item.value);
                        bind_initializer(&mut partial, &name, item, expr);
                        checked.insert(field.var, item);
                        continue;
                    }
                    Err(e)
                        if !blocked
                            || e.unit.is_some()
                            || !matches!(
                                e.kind,
                                crate::ErrorKind::Invalid | crate::ErrorKind::Unsupported
                            ) =>
                    {
                        return Err(e);
                    }
                    _ => {}
                }
            } else if last_label.is_some_and(|last| i < last) {
                // The expression synthesizes its own type. Let later labels
                // use it, but keep it out of substitutions into the row
                // until its declared type has also been checked.
                match self.term(expr, &mut partial, None, d) {
                    Ok(item) if self.kernel.is_symbol_type(item.ty) => {
                        bind_initializer(&mut partial, &name, item, expr);
                        checked.insert(field.var, item);
                        blocked = true;
                        continue;
                    }
                    Err(e)
                        if e.unit.is_some()
                            || !matches!(
                                e.kind,
                                crate::ErrorKind::Invalid | crate::ErrorKind::Unsupported
                            ) =>
                    {
                        return Err(e);
                    }
                    _ => {}
                }
            }
            blocked = true;
            // A deferred field shadows any outer binding of the same name,
            // including in later computed labels.
            partial.names.remove(&name);
        }
        if blocked {
            self.finish_fields(&ordered, &unavailable, &mut checked, known, env, d)?;
        }
        let values = ordered
            .into_iter()
            .map(|(field, _)| (field.name.clone(), checked[&field.var].value))
            .collect();
        Ok(Item {
            value: self.kernel.put(Node::Record(values))?,
            ty,
        })
    }
}

fn bind_initializer(scope: &mut Env, key: &Symbol, item: Item, expr: &Expr) {
    if let Some(trace) = &mut scope.usage {
        trace.initializer(key, expr);
    }
    bind_field(scope, key, item);
}

fn bind_field(scope: &mut Env, key: &Symbol, item: Item) {
    scope.names.insert(key.clone(), item);
}

fn scope_contains(row: &[Field], name: &Symbol) -> bool {
    row.iter().any(|field| &field.name == name)
}

fn define(
    env: &mut Env,
    defined: &mut alloc::collections::BTreeSet<Symbol>,
    key: &Symbol,
    item: Item,
    at: &core::ops::Range<usize>,
) -> Result<()> {
    if !defined.insert(key.clone()) {
        return Err(Diagnostic::new(
            at.clone(),
            format!("duplicate definition {key}"),
        ));
    }
    env.names.insert(key.clone(), item);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn word_converter_reuses_an_existing_index_profile() -> Result<()> {
        let compiler = Compiler::new();
        let mut kernel = Kernel::new(compiler.limits)?;
        {
            let mut checker = Checker::new(&compiler, &mut kernel);
            checker.standard_core()?;
            checker.coverage_library()?;
        }
        assert!(kernel.word_nat_u64.is_none());
        let distance = kernel.distance_step;
        assert!(distance.is_some());
        let conversion = word_nat_u64(&mut kernel)?;
        assert_eq!(kernel.word_nat_u64, Some(conversion));
        assert_eq!(kernel.distance_step, distance);
        let mut limits = compiler.limits;
        limits.steps = 1_000;
        let mut baseline = Kernel::new(limits)?;
        let mut limited = Kernel::new(limits)?;
        word_nat_u64(&mut limited)?;
        for _ in 0..=1_000 {
            assert_eq!(limited.spend(1).is_ok(), baseline.spend(1).is_ok());
        }
        Ok(())
    }
}
