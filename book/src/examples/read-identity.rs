#![cfg_attr(identity_reader_no_std, no_std)]

extern crate alloc;

#[path = "comment-scanner.rs"]
mod comments;
#[allow(dead_code)]
#[path = "quoted-token.rs"]
mod quotes;
#[allow(dead_code)]
#[path = "reader-tokens.rs"]
mod reader_tokens;
#[path = "replay-identity.rs"]
pub mod replay;
pub use reader_tokens::Diagnostic;
use reader_tokens::{scan, source_text, Checked, Parser, Token};

include!("agda-text.rs");

use alloc::boxed::Box;
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec::Vec;
use core::cell::OnceCell;
use core::cmp::Ordering;
use core::ffi::c_void;
use core::fmt::{self, Display, Formatter, Write};

impl<'a> Token<'a> {
    fn key(self) -> &'a str {
        self.decoded_name.unwrap_or(self.text)
    }
}

type Field = (usize, Rc<Term>);

#[derive(Clone)]
enum Slot {
    Local(String),
    RowType(String),
    Record(String, Option<Rc<Term>>),
    Literal(String, Rc<[Field]>),
    Alias(String, Rc<Term>),
    Field {
        record: Rc<str>,
        key: String,
        value: Rc<Term>,
    },
    Family(String),
    Constructor {
        owner: usize,
        key: String,
    },
    Anonymous,
}

impl Slot {
    // Record fields and function parameters introduce the same kind of binder.
    fn parameter(scope: &[Slot], name: String, ty: &Term) -> Self {
        if ty.record_result(scope, 0) {
            Self::Record(name, None)
        } else {
            Self::Local(name)
        }
    }

    fn alias(scope: &[Slot], name: String, value: Rc<Term>) -> Self {
        // Keep a call result in its own slot. Agda checks any projection from it.
        if matches!(&*value, Term::Get(..) | Term::Literal(_)) || value.record_call(scope) {
            Self::Record(name, Some(value))
        } else {
            Self::Alias(name, value)
        }
    }

    fn named(&self, name: &str) -> bool {
        match self {
            Self::Local(n)
            | Self::RowType(n)
            | Self::Record(n, _)
            | Self::Literal(n, _)
            | Self::Family(n)
            | Self::Alias(n, _) => n == name,
            Self::Field { record, .. } => record.as_ref() == name,
            Self::Constructor { .. } | Self::Anonymous => false,
        }
    }
}

struct Qualification {
    family: usize,
    supplied: usize,
    key: core::ops::Range<usize>,
}

// Big-endian decimal digits, with no leading zero. Share them across substitutions.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
struct Level(Rc<[u8]>);

const LEVEL_LIMIT: &str = "universe level exceeds 640 decimal digits in this reader";

impl Level {
    fn read(token: Token<'_>) -> Checked<Self> {
        const LIMIT: usize = 640;
        let (base, coefficient, shift) = token.integer_parts()?;
        let mut digits: Vec<u8> = Vec::new();
        for c in coefficient.chars().filter(|&c| c != '_' && c != '.') {
            let mut carry = c.to_digit(base).unwrap() as u8;
            for d in &mut digits {
                carry += *d * base as u8;
                *d = carry % 10;
                carry /= 10;
            }
            while carry > 0 {
                digits.push(carry % 10);
                carry /= 10;
            }
            if digits.len() > LIMIT {
                return Err(token.error(LEVEL_LIMIT));
            }
        }
        if shift > (LIMIT - digits.len()) as i128 {
            return Err(token.error(LEVEL_LIMIT));
        }
        digits.reverse();
        digits.resize(digits.len() + shift as usize, 0);
        Ok(Self(digits.into()))
    }

    fn successor(&self) -> Self {
        let mut digits = self.0.to_vec();
        for d in digits.iter_mut().rev() {
            if *d < 9 {
                *d += 1;
                return Self(digits.into());
            }
            *d = 0;
        }
        digits.insert(0, 1);
        Self(digits.into())
    }
}

impl Ord for Level {
    fn cmp(&self, other: &Self) -> Ordering {
        (self.0.len(), &self.0).cmp(&(other.0.len(), &other.0))
    }
}

impl PartialOrd for Level {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Display for Level {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        if self.0.is_empty() {
            return f.write_char('0');
        }
        for d in self.0.iter() {
            f.write_char((b'0' + d) as char)?;
        }
        Ok(())
    }
}

// Signature checking also visits unshifted copies of the same syntax.
// Only the printer uses this expansion. Every check infers the receiver again.
#[derive(Debug, PartialEq)]
struct Selection {
    receiver: Term,
    key: String,
    span: core::ops::Range<usize>,
    expansion: OnceCell<(Term, Term)>,
}

#[derive(Clone, Debug, PartialEq)]
enum Term {
    Var(usize),
    U(Level),
    ProfileUnit(usize),
    Pi(Box<Term>, Box<Term>),
    Lam(Box<Header>, Box<Term>),
    App(Box<Term>, Box<Term>),
    Select(Rc<Selection>),
    Row(Vec<Field>),
    Literal(Vec<Field>),
    Get(usize, Box<Term>),
}

impl Term {
    fn app(self, argument: Self) -> Self {
        Self::App(Box::new(self), Box::new(argument))
    }

    fn pi(domain: Self, result: Self) -> Self {
        Self::Pi(Box::new(domain), Box::new(result))
    }

    // Leave &{} neutral through parentheses. Only value positions need a builder.
    fn into_value(self) -> Self {
        match self {
            Self::Row(fields) if fields.is_empty() => Self::Literal(fields),
            other => other,
        }
    }

    fn literal_syntax(&self) -> bool {
        matches!(self, Self::Literal(_)) || matches!(self, Self::Row(fields) if fields.is_empty())
    }

    fn needs_builder(&self) -> bool {
        match self {
            Self::Literal(_) => true,
            Self::Select(site) => site.receiver.needs_builder(),
            Self::App(f, a) | Self::Pi(f, a) => f.needs_builder() || a.needs_builder(),
            Self::Lam(_, v) | Self::Get(_, v) => v.needs_builder(),
            _ => false,
        }
    }

    // The record checker validates these projections, including partial calls.
    fn record_result(&self, scope: &[Slot], mut depth: usize) -> bool {
        let mut head = self;
        loop {
            match head {
                Self::App(f, _) => head = f,
                Self::Pi(_, body) => {
                    depth += 1;
                    head = body;
                }
                Self::Var(i) if *i >= depth => {
                    return matches!(scope[scope.len() - 1 - (*i - depth)], Slot::RowType(_))
                }
                Self::Row(_) => return true,
                _ => return false,
            }
        }
    }

    fn record_call(&self, scope: &[Slot]) -> bool {
        let mut head = self;
        loop {
            match head {
                Self::App(_, arg) if matches!(**arg, Self::Literal(_)) => return true,
                Self::App(f, _) => head = f,
                Self::Get(..) => return matches!(self, Self::App(..)),
                Self::Lam(h, _) => return h.result.record_result(scope, h.domains.len()),
                Self::Var(i) => return matches!(scope[scope.len() - 1 - i], Slot::Record(..)),
                _ => return false,
            }
        }
    }

    // Only outer products bind constructor fields. Parentheses preserve them.
    fn constructor_header(self) -> Header {
        let mut domains = Vec::new();
        let mut result = self;
        while let Self::Pi(domain, rest) = result {
            domains.push(*domain);
            result = *rest;
        }
        Header { domains, result }
    }
}

#[derive(Clone, Debug, PartialEq)]
struct Header {
    domains: Vec<Term>,
    result: Term,
}

impl Header {
    fn signature(self) -> Term {
        self.domains
            .into_iter()
            .rev()
            .fold(self.result, |rest, domain| Term::pi(domain, rest))
    }

    fn plain(result: Term) -> Self {
        Self {
            domains: Vec::new(),
            result,
        }
    }
}

struct Family {
    header: Header,
    constructors: Vec<(String, Header)>,
}

enum Definition {
    Given(Header, Rc<Term>),
    Inferred(OnceCell<Term>, Rc<Term>),
    Packed(Option<Term>, Rc<[Field]>),
}

enum Declaration {
    Family(Family),
    Define(Definition),
}

struct Reading {
    qualifications: Vec<Qualification>,
    needs_inference: bool,
    record_keys: Option<Vec<String>>,
    // One source range per binding, followed by the final expression.
    spans: Vec<core::ops::Range<usize>>,
    declarations: Vec<Declaration>,
    // Bindings after the last family stay in the body as nested lets.
    definitions: Vec<Definition>,
    body: Term,
}

impl Display for Term {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Self::Var(i) => write!(f, "(var {i})"),
            Self::U(i) => write!(f, "(U {i})"),
            Self::ProfileUnit(n) => write!(f, "(profileUnit {n})"),
            Self::Pi(a, b) => write!(f, "(Pi {a} {b})"),
            Self::Lam(h, body) => write!(f, "(abstraction {h} {body})"),
            Self::App(t, u) => write!(f, "(App {t} {u})"),
            Self::Row(fields) => {
                for (k, ty) in fields {
                    write!(f, "(RCons on {k} {ty} ")?;
                }
                f.write_str("(RNil on)")?;
                for _ in fields {
                    f.write_char(')')?;
                }
                Ok(())
            }
            Self::Literal(_) => Err(fmt::Error),
            Self::Get(key, r) => write!(f, "(Get on {key} {r})"),
            Self::Select(site) => {
                let (ty, body) = site.expansion.get().ok_or(fmt::Error)?;
                write!(f, "(Let {ty} {} {body})", site.receiver)
            }
        }
    }
}

impl Display for Header {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        for domain in &self.domains {
            write!(f, "(bind {domain} ")?;
        }
        write!(f, "(result {})", self.result)?;
        for _ in &self.domains {
            f.write_char(')')?;
        }
        Ok(())
    }
}

fn list<T>(
    f: &mut Formatter<'_>,
    items: &[T],
    item: impl Fn(&mut Formatter<'_>, &T) -> fmt::Result,
) -> fmt::Result {
    if items.is_empty() {
        return f.write_str("[]");
    }
    f.write_char('(')?;
    for x in items {
        item(f, x)?;
        f.write_str(" ∷ ")?;
    }
    f.write_str("[])")
}

impl Display for Definition {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Self::Given(h, v) if h.domains.is_empty() => write!(f, "{} {v}", h.result),
            Self::Given(h, v) => write!(f, "(signature {h}) (abstraction {h} {v})"),
            Self::Inferred(cell, v) => write!(f, "{} {v}", cell.get().ok_or(fmt::Error)?),
            Self::Packed(ty, fields) => {
                if let Some(ty) = ty {
                    write!(f, "{ty} ")?;
                }
                entries(f, fields)
            }
        }
    }
}

fn entries(f: &mut Formatter<'_>, fields: &[Field]) -> fmt::Result {
    list(f, fields, |f, (k, _)| write!(f, "{k}"))?;
    f.write_str(" (")?;
    for (_, v) in fields {
        if let Term::Literal(inner) = &**v {
            f.write_str("(nested ")?;
            entries(f, inner)?;
            f.write_str(") within ")?;
        } else if v.needs_builder() {
            write!(f, "{} then ", Build(v))?;
        } else {
            write!(f, "{v} ▹ ")?;
        }
    }
    f.write_str("end)")
}

fn lambda(f: &mut Formatter<'_>, h: &Header, body: &Term) -> fmt::Result {
    if let Term::Literal(fields) = body {
        write!(f, "(returning {h} ")?;
        entries(f, fields)?;
        f.write_char(')')
    } else {
        write!(f, "(under {h} {})", Build(body))
    }
}

// Emit an expression that RecordSource can also read from an earlier initializer.
struct Build<'a>(&'a Term);

impl Display for Build<'_> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self.0 {
            Term::App(head, arg) => match &**arg {
                Term::Literal(fields) => {
                    write!(f, "(operand {} ", Build(head))?;
                    entries(f, fields)?;
                    f.write_char(')')
                }
                _ => write!(f, "(call {} {})", Build(head), Build(arg)),
            },
            Term::Lam(h, v) if v.needs_builder() => lambda(f, h, v),
            Term::Get(k, t) if t.needs_builder() => write!(f, "(projected {k} {})", Build(t)),
            raw => write!(f, "(finish {raw})"),
        }
    }
}

impl Display for Reading {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let records = self.record_keys.is_some();
        f.write_str(if records {
            "recordReading (let open Prefix in "
        } else {
            "reading "
        })?;
        list(f, &self.declarations, |f, entry| match entry {
            Declaration::Define(d) => write!(f, "(define {d})"),
            Declaration::Family(family) => {
                write!(f, "(decl {} ", family.header)?;
                list(f, &family.constructors, |f, (key, signature)| {
                    write!(f, "(keyed {} {signature})", agda_text(key))
                })?;
                f.write_char(')')
            }
        })?;
        if let Some(keys) = &self.record_keys {
            f.write_str(") ")?;
            list(f, keys, |f, k| f.write_str(&agda_text(k)))?;
            f.write_str(" (let open RecordSource in")?;
        }
        for d in &self.definitions {
            let op = match d {
                Definition::Packed(Some(_), _) => "pack",
                Definition::Packed(None, _) => "synthesize",
                Definition::Given(h, v) if records && v.needs_builder() => {
                    f.write_str(" (bindValue ")?;
                    lambda(f, h, v)?;
                    write!(f, " (assign (signature {h}))")?;
                    continue;
                }
                Definition::Inferred(_, v) if records && v.needs_builder() => {
                    write!(f, " (bindValue {} inferLocal", Build(v))?;
                    continue;
                }
                Definition::Inferred(_, v) if records => {
                    write!(f, " (inferLocal {v}")?;
                    continue;
                }
                _ if records => "assign",
                _ => "Let",
            };
            write!(f, " ({op} {d}")?;
        }
        if records && self.body.needs_builder() {
            write!(f, " (inScope {})", Build(&self.body))?;
        } else if records {
            write!(f, " (inScope (finish {}))", self.body)?;
        } else {
            write!(f, " {}", self.body)?;
        }
        for _ in &self.definitions {
            f.write_char(')')?;
        }
        if records {
            f.write_char(')')?;
        }
        Ok(())
    }
}

const COPY_LIMIT: &str = "constructor alias expansion exceeds the fixture limit";

struct Reader<'a> {
    tokens: Parser<'a>,
    qualifications: Vec<Qualification>,
    rust_site: Option<core::ops::Range<usize>>,
    record_keys: Option<Vec<String>>,
    whole_records: bool,
    copies: replay::Budget,
}

impl<'a> Reader<'a> {
    fn new(rest: &'a [Token<'a>], end: usize) -> Self {
        Self {
            tokens: Parser { rest, end },
            qualifications: Vec::new(),
            rust_site: None,
            record_keys: None,
            whole_records: false,
            copies: replay::Budget::new(replay::WORK_LIMIT),
        }
    }

    // Raw record keys are small naturals. Intern decoded names once for the entire body.
    fn record_key(&mut self, key: &str) -> usize {
        let keys = self.record_keys.get_or_insert_default();
        if let Some(i) = keys.iter().position(|k| k == key) {
            return i;
        }
        keys.push(key.into());
        keys.len() - 1
    }

    // Follow a projection back to a family without reducing a call or guessing a key.
    // Each slice ends with the selected field. Its prefix binds the earlier names.
    fn projected_family(
        &mut self,
        scope: &[Slot],
        receiver: &Term,
    ) -> Result<Option<Term>, replay::Failure> {
        let mut end = scope.len();
        let mut path_fields: Vec<&[Field]> = Vec::new();
        let mut term = receiver;
        let mut path = Vec::new();
        let mut args = Vec::new();
        'follow: loop {
            self.copies.step()?;
            let fields: &[Field] = match term {
                // Rebuilding field references needs a named root for every literal.
                Term::Get(_, r) if matches!(**r, Term::Literal(_)) => return Ok(None),
                Term::Get(k, r) => {
                    path.push(*k);
                    term = r;
                    continue;
                }
                Term::App(f, a) if path.is_empty() => {
                    for _ in &path_fields {
                        self.copies.step()?;
                    }
                    args.push((a, end, path_fields.clone()));
                    term = f;
                    continue;
                }
                Term::Literal(fields) => fields,
                Term::Var(i) => {
                    let mut offset = *i;
                    while let Some(fields) = path_fields.pop() {
                        let earlier = fields.len() - 1;
                        if offset < earlier {
                            let pos = earlier - 1 - offset;
                            term = &fields[pos].1;
                            path_fields.push(&fields[..=pos]);
                            continue 'follow;
                        }
                        offset -= earlier;
                    }
                    if offset >= end {
                        return Ok(None);
                    }
                    end -= offset + 1;
                    match &scope[end] {
                        Slot::Record(_, Some(v))
                        | Slot::Alias(_, v)
                        | Slot::Field { value: v, .. } => {
                            term = v;
                            continue;
                        }
                        Slot::Literal(_, fields) => fields,
                        Slot::Family(_) if path.is_empty() => {
                            let mut family = Term::Var(scope.len() - 1 - end);
                            for (arg, base, frames) in args.into_iter().rev() {
                                family = family.app(arg.shift(
                                    0,
                                    replay::Shift::Fields(&frames, scope.len() - base),
                                    &mut self.copies,
                                )?);
                            }
                            return Ok(Some(family));
                        }
                        _ => return Ok(None),
                    }
                }
                _ => return Ok(None),
            };
            let Some(k) = path.pop() else { return Ok(None) };
            let Some(pos) = fields.iter().position(|(key, _)| *key == k) else {
                return Ok(None);
            };
            term = &fields[pos].1;
            path_fields.push(&fields[..=pos]);
        }
    }

    // Retain the receiver's arguments in place. Only the head becomes a constructor.
    fn qualify(&mut self, scope: &[Slot], mut receiver: Term, key: Token<'_>) -> Checked<Term> {
        if receiver.record_call(scope) {
            // A family may itself take an empty record type as an argument.
            let Some(family) = self
                .projected_family(scope, &receiver)
                .map_err(|_| key.error(COPY_LIMIT))?
            else {
                return Ok(Term::Get(self.record_key(key.key()), Box::new(receiver)));
            };
            receiver = family;
        }
        let mut head = &mut receiver;
        let mut supplied = 0;
        loop {
            match head {
                Term::App(f, _) => {
                    head = f;
                    supplied += 1;
                }
                Term::Get(..) => {
                    if let Some(family) = self
                        .projected_family(scope, head)
                        .map_err(|_| key.error(COPY_LIMIT))?
                    {
                        *head = family;
                        continue;
                    }
                    return Ok(Term::Get(self.record_key(key.key()), Box::new(receiver)));
                }
                Term::Var(i) => {
                    let owner = scope.len() - 1 - *i;
                    if let Slot::Alias(_, value) | Slot::Field { value, .. } = &scope[owner] {
                        *head = value
                            .shift(0, replay::Shift::Add(*i + 1), &mut self.copies)
                            .map_err(|_| key.error(COPY_LIMIT))?;
                        continue;
                    }
                    let root = match &scope[owner] {
                        Slot::Family(name) => name,
                        Slot::Local(_) if supplied != 0 => break,
                        Slot::Record(..) | Slot::Literal(..) if supplied == 0 => {
                            return Ok(Term::Get(self.record_key(key.key()), Box::new(receiver)));
                        }
                        Slot::Local(name) => {
                            return Err(key.error(format!(
                                "no constructor {name}.{} in this scope (expected a family or a direct alias)",
                                key.text
                            )));
                        }
                        _ => break,
                    };
                    let slot = scope
                        .iter()
                        .rev()
                        .position(|s| match s {
                            Slot::Constructor { owner: id, key: k } => {
                                *id == owner && k == key.key()
                            }
                            _ => false,
                        })
                        .ok_or_else(|| {
                            key.error(format!("no constructor {root}.{} in this scope", key.text))
                        })?;
                    if supplied != 0 {
                        let family = scope[..owner]
                            .iter()
                            .filter(|s| matches!(s, Slot::Family(_)))
                            .count();
                        self.qualifications.push(Qualification {
                            family,
                            supplied,
                            key: key.start..key.start + key.text.len(),
                        });
                    }
                    *i = slot;
                    return Ok(receiver);
                }
                _ => break,
            }
        }
        if supplied == 0 || !matches!(head, Term::Var(_) | Term::Lam(..)) {
            return Err(key.error("expected a family as the constructor receiver"));
        }
        self.rust_site
            .get_or_insert(key.start..key.start + key.text.len());
        Ok(Term::Select(Rc::new(Selection {
            receiver,
            key: key.key().into(),
            span: key.start..key.start + key.text.len(),
            expansion: OnceCell::new(),
        })))
    }

    fn brace_form(&self, prefix: &str) -> bool {
        self.tokens.peek() == prefix && self.tokens.rest.get(1).is_some_and(|t| t.text == "{")
    }

    fn empty_record(&self) -> bool {
        self.brace_form("&") && self.tokens.rest.get(2).is_some_and(|t| t.text == "}")
    }

    fn record_form(&self, separator: &str) -> bool {
        if self.empty_record() {
            return separator == ":";
        }
        self.brace_form("&") && self.tokens.rest.get(3).is_some_and(|t| t.text == separator)
    }

    // Keep grouping around a literal transparent in both bindings and applications.
    fn value_groups(&mut self) -> Option<usize> {
        let start = self.tokens.rest;
        while self.tokens.eat("(") {}
        if self.record_form("=") {
            Some(start.len() - self.tokens.rest.len())
        } else {
            self.tokens.rest = start;
            None
        }
    }

    fn close_groups(&mut self, groups: usize) -> Checked<()> {
        for _ in 0..groups {
            self.tokens.expect(")")?;
        }
        Ok(())
    }

    fn dot_key(&mut self) -> Checked<Token<'a>> {
        if self.brace_form("@") {
            return Err(self.tokens.current().error("expected a bare or quoted key"));
        }
        self.tokens.identifier()
    }

    fn reference(&mut self, scope: &[Slot]) -> Checked<Term> {
        let root = self.tokens.identifier()?;
        let slot = scope
            .iter()
            .rev()
            .position(|s| s.named(root.key()))
            .ok_or_else(|| root.error(format!("unknown name {}", root.text)))?;
        if let Slot::Field { record, .. } = &scope[scope.len() - 1 - slot] {
            if self.tokens.peek() != "." {
                self.whole_records = true;
            }
            self.tokens.expect(".")?;
            let key = self.dot_key()?;
            return scope
                .iter()
                .rev()
                .position(|s| match s {
                    Slot::Field {
                        record: r, key: k, ..
                    } => r == record && k == key.key(),
                    _ => false,
                })
                .map(Term::Var)
                .ok_or_else(|| key.error(format!("no field {}.{}", root.text, key.text)));
        }
        Ok(Term::Var(slot))
    }

    fn application(&mut self, scope: &[Slot]) -> Checked<Term> {
        let mut term: Option<Term> = None;
        loop {
            let mut arg = if self.tokens.eat("(") {
                let t = self.expr(scope)?;
                self.tokens.expect(")")?;
                t
            } else if self.tokens.eat("{") {
                self.tokens.expect("}")?;
                Term::ProfileUnit(scope.len())
            } else if self.brace_form("$") {
                self.tokens.expect("$")?;
                self.tokens.expect("{")?;
                let i = Level::read(self.tokens.current())?;
                self.tokens.rest = &self.tokens.rest[1..];
                self.tokens.expect("}")?;
                Term::U(i)
            } else if self.record_form(":") {
                Term::Row(self.keyed_fields(scope, ":")?)
            } else if self.record_form("=") {
                Term::Literal(self.keyed_fields(scope, "=")?)
            } else if self.brace_form("&") || self.brace_form("#") || self.brace_form("@") {
                return Err(self
                    .tokens
                    .current()
                    .error("unsupported brace form in an operand"));
            } else if self.tokens.current().is_name()
                && !matches!(self.tokens.peek(), "^" | "&@" | "#@")
            {
                self.reference(scope)?
            } else {
                break;
            };
            if arg.literal_syntax() {
                let Some(head) = term else { return Ok(arg) };
                term = Some(head.app(arg.into_value()));
                continue;
            }
            while self.tokens.eat(".") {
                let key = self.dot_key()?;
                arg = self.qualify(scope, arg, key)?;
            }
            term = Some(match term {
                None => arg,
                Some(f) => f.app(arg),
            });
        }
        term.ok_or_else(|| {
            self.tokens
                .current()
                .error(format!("expected a term, found {:?}", self.tokens.peek()))
        })
    }

    fn expr(&mut self, scope: &[Slot]) -> Checked<Term> {
        self.expression(scope, false)
    }

    // At annotation depth the enclosing definition or function owns the next '='.
    fn expression(&mut self, scope: &[Slot], annotation: bool) -> Checked<Term> {
        if self.tokens.eat("\\") {
            return self.abstraction(scope, annotation);
        }
        let start = self.tokens.current();
        let head = self.application(scope)?;
        if !head.literal_syntax() && self.tokens.eat("\\") {
            return Ok(head.app(self.abstraction(scope, annotation)?));
        }
        if !self.tokens.eat("->") {
            return Ok(head);
        }
        let mut inner = scope.to_vec();
        inner.push(Slot::Anonymous);
        let tail = self.expression(&inner, annotation)?;
        if head.needs_builder() || tail.needs_builder() {
            return Err(start.error("record arguments in products are outside this fixture"));
        }
        Ok(Term::pi(head, tail))
    }

    fn raw(&mut self, scope: &[Slot], annotation: bool) -> Checked<Term> {
        let start = self.tokens.current();
        let value = self.expression(scope, annotation)?;
        if value.needs_builder() {
            return Err(
                start.error("record arguments in type annotations are outside this fixture")
            );
        }
        Ok(value)
    }

    fn abstraction(&mut self, scope: &[Slot], annotation: bool) -> Checked<Term> {
        let mut inner = scope.to_vec();
        let h = self.lambda_header(&mut inner)?;
        if !annotation && self.tokens.eat("=") {
            return Ok(Term::Lam(
                Box::new(h),
                Box::new(self.expr(&inner)?.into_value()),
            ));
        }
        Ok(h.signature())
    }

    fn binders(&mut self, scope: &mut Vec<Slot>) -> Checked<Vec<Term>> {
        let mut domains = Vec::new();
        loop {
            self.tokens.expect("(")?;
            let name = if self.tokens.eat("_") {
                None
            } else {
                Some(self.tokens.identifier()?.key().into())
            };
            self.tokens.expect(":")?;
            let ty = self.raw(scope, false)?;
            self.tokens.expect(")")?;
            scope.push(match name {
                Some(n) => Slot::parameter(scope, n, &ty),
                None => Slot::Anonymous,
            });

            domains.push(ty);
            if self.tokens.peek() != "(" {
                return Ok(domains);
            }
        }
    }

    fn lambda_header(&mut self, scope: &mut Vec<Slot>) -> Checked<Header> {
        let domains = self.binders(scope)?;
        self.tokens.expect("->")?;
        let result = self.raw(scope, true)?;
        Ok(Header { domains, result })
    }

    fn constructor(&mut self, scope: &[Slot], header_arity: usize) -> Checked<Header> {
        if self.tokens.eat(":") {
            return Ok(self.expr(scope)?.constructor_header());
        }
        let fields = if self.tokens.peek() == "(" {
            self.binders(&mut scope.to_vec())?
        } else {
            Vec::new()
        };
        // The implicit result uses self and the original header variables.
        // Each stored field pushes those slots one position farther away.
        let self_slot = fields.len() + header_arity;
        let mut result = Term::Var(self_slot);
        for i in (fields.len()..self_slot).rev() {
            result = result.app(Term::Var(i));
        }
        Ok(Header {
            domains: fields,
            result,
        })
    }

    fn family(
        &mut self,
        key: &str,
        scope: &mut Vec<Slot>,
        mut inner: Vec<Slot>,
        header: Header,
    ) -> Checked<Family> {
        let owner = scope.len();
        // The family is in scope in constructor signatures, outside the header binders.
        inner.insert(owner, Slot::Family(key.into()));
        let header_arity = inner.len() - owner - 1;
        let mut constructors: Vec<(String, Header)> = Vec::new();
        self.tokens.expect("{")?;
        while !self.tokens.eat("}") {
            let k = self.tokens.identifier()?;
            if constructors.iter().any(|(name, _)| name == k.key()) {
                return Err(k.error(format!("duplicate constructor {key}.{}", k.text)));
            }
            let signature = self.constructor(&inner, header_arity)?;
            self.tokens.expect(";")?;
            constructors.push((k.key().into(), signature));
        }
        scope.push(Slot::Family(key.into()));
        scope.extend(constructors.iter().map(|(key, _)| Slot::Constructor {
            owner,
            key: key.clone(),
        }));
        Ok(Family {
            header,
            constructors,
        })
    }

    // Both forms bind earlier keys. Only value fields have definitions to unfold.
    fn fields(&mut self, scope: &[Slot], separator: &str) -> Checked<Vec<(Token<'a>, Rc<Term>)>> {
        self.tokens.expect("&")?;
        self.tokens.expect("{")?;
        if self.tokens.eat("}") {
            return Ok(Vec::new());
        }
        let mut inner = scope.to_vec();
        let mut fields = Vec::new();
        loop {
            let key = self.tokens.identifier()?;
            if inner[scope.len()..]
                .iter()
                .any(|slot| slot.named(key.key()))
            {
                return Err(key.error(format!("duplicate field {}", key.text)));
            }
            self.tokens.expect(separator)?;
            let value = Rc::new(if separator == ":" {
                self.raw(&inner, false)?
            } else {
                self.expr(&inner)?.into_value()
            });
            inner.push(if separator == ":" {
                Slot::parameter(&inner, key.key().into(), &value)
            } else {
                Slot::alias(&inner, key.key().into(), value.clone())
            });
            fields.push((key, value));
            if !self.tokens.eat(";") || self.tokens.peek() == "}" {
                self.tokens.expect("}")?;
                return Ok(fields);
            }
        }
    }

    fn keyed_fields(&mut self, scope: &[Slot], separator: &str) -> Checked<Vec<Field>> {
        let fields = self.fields(scope, separator)?;
        // An empty record still needs the record replay even though it interns no keys.
        self.record_keys.get_or_insert_default();
        Ok(fields
            .into_iter()
            .map(|(k, v)| (self.record_key(k.key()), v))
            .collect())
    }

    fn unit(&mut self) -> Checked<Reading> {
        let inferred = |d: &Definition| matches!(d, Definition::Inferred(..));
        let mut scope = Vec::<Slot>::new();
        let mut spans = Vec::new();
        let mut declarations = Vec::new();
        let mut definitions = Vec::new();
        while self.tokens.current().is_name()
            && matches!(self.tokens.rest.get(1).map(|t| t.text), Some(":" | "="))
        {
            let key = self.tokens.identifier()?;
            if scope.iter().any(|slot| slot.named(key.key())) {
                return Err(key.error(format!("duplicate unit binding {}", key.text)));
            }
            let annotation = if self.tokens.eat(":") {
                Some(Header::plain(self.raw(&scope, true)?))
            } else {
                None
            };
            self.tokens.expect("=")?;
            if let Some(groups) = self.value_groups() {
                if annotation.is_some() || self.whole_records || self.record_keys.is_some() {
                    let fields: Rc<[Field]> = self.keyed_fields(&scope, "=")?.into();
                    definitions.push(Definition::Packed(
                        annotation.map(|h| h.result),
                        fields.clone(),
                    ));
                    spans.push(key.start..key.start + key.text.len());
                    scope.push(Slot::Literal(key.key().into(), fields));
                } else {
                    // Direct projections of an inferred literal keep the original let expansion.
                    let record: Rc<str> = key.key().into();
                    let fields = self.fields(&scope, "=")?;
                    self.whole_records |= self.record_keys.is_some();
                    for (k, value) in fields {
                        scope.push(Slot::Field {
                            record: record.clone(),
                            key: k.key().into(),
                            value: value.clone(),
                        });
                        spans.push(k.start..k.start + k.text.len());
                        definitions.push(Definition::Inferred(OnceCell::new(), value));
                    }
                }
                self.close_groups(groups)?;
                self.tokens.expect(";")?;
                continue;
            }
            spans.push(key.start..key.start + key.text.len());
            let (annotation, value) = if annotation.is_some() {
                (annotation, self.expr(&scope)?)
            } else {
                let mut inner = scope.clone();
                let h = if self.tokens.eat("\\") {
                    let h = self.lambda_header(&mut inner)?;
                    self.tokens.expect("=")?;
                    Some(h)
                } else {
                    None
                };
                if self.brace_form("#") {
                    self.tokens.expect("#")?;
                    let h = h.unwrap_or_else(|| Header::plain(Term::U(Level::default())));
                    let family = self.family(key.key(), &mut scope, inner, h)?;
                    if self.record_keys.is_some() {
                        return Err(
                            key.error("whole records must follow the last family in this fixture")
                        );
                    }
                    if let Some(i) = definitions.iter().position(inferred) {
                        self.rust_site
                            .get_or_insert_with(|| spans[declarations.len() + i].clone());
                    }
                    declarations.extend(definitions.drain(..).map(Declaration::Define));
                    declarations.push(Declaration::Family(family));
                    self.tokens.expect(";")?;
                    continue;
                }
                match (h, self.expr(&inner)?) {
                    (Some(h), v) => (Some(h), v.into_value()),
                    (None, Term::Lam(h, body)) => (Some(*h), *body),
                    local => local,
                }
            };
            if matches!(&value, Term::Row(fields) if fields.is_empty()) {
                let fields = Rc::<[Field]>::from([]);
                definitions.push(Definition::Packed(
                    annotation.map(|h| h.result),
                    fields.clone(),
                ));
                scope.push(Slot::Literal(key.key().into(), fields));
                self.tokens.expect(";")?;
                continue;
            }
            let value = Rc::new(value);
            let name = key.key().into();
            let alias = annotation.as_ref().is_none_or(|h| h.domains.is_empty())
                && matches!(&*value, Term::Var(_) | Term::App(..) | Term::Get(..));
            scope.push(if matches!(&*value, Term::Row(_)) {
                Slot::RowType(name)
            } else if let Some(h) = annotation
                .as_ref()
                .filter(|h| h.result.record_result(&scope, h.domains.len()))
            {
                // A stripped function body still needs its formal parameters.
                Slot::Record(name, h.domains.is_empty().then(|| value.clone()))
            } else if alias {
                Slot::alias(&scope, name, value.clone())
            } else {
                Slot::Local(name)
            });
            definitions.push(match annotation {
                Some(h) => Definition::Given(h, value),
                None => Definition::Inferred(OnceCell::new(), value),
            });
            self.tokens.expect(";")?;
        }
        spans.push(self.tokens.current().start..self.tokens.end);
        let body = if self.tokens.rest.is_empty() {
            Term::ProfileUnit(scope.len())
        } else {
            match self.expr(&scope)?.into_value() {
                // Bind a final literal once and return the binding.
                Term::Literal(fields) => {
                    definitions.push(Definition::Packed(None, fields.into()));
                    spans.push(spans.last().unwrap().clone());
                    Term::Var(0)
                }
                other => other,
            }
        };
        if !self.tokens.rest.is_empty() {
            return Err(self.tokens.current().error(format!(
                "unexpected trailing token {:?}",
                self.tokens.peek()
            )));
        }
        let needs_inference = if self.record_keys.is_none() {
            self.rust_site.is_some() || definitions.iter().any(inferred)
        } else {
            if let Some(range) = self.rust_site.take() {
                return Err(Diagnostic {
                    range,
                    message: "this fixture cannot combine whole records with inferred bindings before the last family or with computed constructor receivers".into(),
                });
            }
            self.whole_records |= scope.iter().any(|slot| matches!(slot, Slot::Field { .. }));
            false
        };
        Ok(Reading {
            record_keys: core::mem::take(&mut self.record_keys),
            qualifications: core::mem::take(&mut self.qualifications),
            needs_inference,
            spans,
            declarations,
            definitions,
            body,
        })
    }
}

pub fn read(input: &[u8]) -> Result<String, Diagnostic> {
    let unit = parse(input)?;
    unit.resolve()?;
    let mut text = String::new();
    write!(text, "{unit}").map_err(|_| Diagnostic {
        range: 0..input.len(),
        message: "incomplete term expansion".into(),
    })?;
    Ok(text)
}

fn parse(input: &[u8]) -> Checked<Reading> {
    let mut names = Vec::new();
    let tokens = proof_tokens(source_text(input)?, &mut names)?;
    parse_tokens(&tokens, input.len())
}

// Keep raw spellings for grammar and byte ranges. Only name lookup uses decoded text.
fn proof_tokens<'a>(input: &'a str, names: &'a mut Vec<String>) -> Checked<Vec<Token<'a>>> {
    names.clear();
    let mut tokens = scan(
        input,
        |_, _| {},
        |text, start| {
            let Some(rest) = text.strip_prefix('`') else {
                return Ok(None);
            };
            let mut src = quotes::source([rest.as_bytes()].into_iter(), false);
            let mut bytes = Vec::new();
            src.quoted(quotes::Quote::Name, |b| bytes.push(b))
                .map_err(|error| Diagnostic {
                    range: start..start + 1 + src.offset,
                    message: format!("invalid quoted name ({error:?})"),
                })?;
            names.push(String::from_utf8(bytes).expect("quoted names contain UTF-8 scalars"));
            Ok(Some(1 + src.offset))
        },
    )?;
    let mut quoted = tokens.iter_mut().filter(|t| t.text.starts_with('`'));
    for name in names {
        quoted
            .next()
            .expect("each decoded name has a token")
            .decoded_name = Some(name);
    }
    debug_assert!(quoted.next().is_none());
    Ok(tokens)
}

fn parse_tokens(rest: &[Token<'_>], end: usize) -> Checked<Reading> {
    let mut reader = Reader::new(rest, end);
    let result = reader.unit();
    if !reader.whole_records {
        return result;
    }
    // Rebuild the scopes once with one slot per record, sharing the copy limit.
    let mut whole = Reader::new(rest, end);
    whole.whole_records = true;
    whole.copies = reader.copies;
    whole.unit()
}

/// Calls one receiver with the parsed term or a source diagnostic.
///
/// # Safety
/// For positive `len`, lend `len` initialized bytes in one allocation, within
/// Rust's slice size limit, and keep them unchanged until the call returns.
/// Both callbacks must accept `context`, return normally, and copy any output
/// bytes they need to keep. The host can carry the unit and revision in `context`.
#[no_mangle]
pub unsafe extern "C" fn fixture_read_identity(
    input: *const u8,
    len: usize,
    context: *mut c_void,
    value: unsafe extern "C" fn(*mut c_void, *const u8, usize),
    diagnostic: unsafe extern "C" fn(*mut c_void, usize, usize, *const u8, usize),
) -> i32 {
    let bytes = if len == 0 {
        &[]
    } else {
        // The caller lends one initialized, readable allocation for this call.
        unsafe { core::slice::from_raw_parts(input, len) }
    };
    match read(bytes) {
        Ok(term) => {
            unsafe { value(context, term.as_ptr(), term.len()) };
            0
        }
        Err(error) => {
            unsafe {
                diagnostic(
                    context,
                    error.range.start,
                    error.range.end,
                    error.message.as_ptr(),
                    error.message.len(),
                )
            };
            1
        }
    }
}

#[cfg(test)]
mod constructor_tests {
    use super::reader_tokens::tokens;
    use super::*;

    #[test]
    fn numeral_boundaries() {
        for (s, expected) in [
            ("-1.25E-2", &["-", "1.25E-2"][..]),
            ("1e+1_0", &["1e+1_0"]),
            ("1.0.1", &["1.0", ".", "1"]),
            ("x.0.1", &["x", ".", "0.1"]),
            ("1e3.5", &["1e3", ".", "5"]),
            ("1.e3", &["1", ".", "e3"]),
            ("1...3", &["1", "...", "3"]),
            ("1.size", &["1", ".", "size"]),
            ("1._0", &["1", ".", "_0"]),
            ("1 . 0", &["1", ".", "0"]),
            ("0x1.0", &["0x1", ".", "0"]),
            ("0x1e+3", &["0x1e", "+", "3"]),
            ("42::[]::ms", &["42", "ms"]),
        ] {
            let spellings: Vec<_> = tokens(s).unwrap().iter().map(|t| t.text).collect();
            assert_eq!(spellings, expected);
        }
        for bad in [
            "0b", "0b102", "0X10", "0xfacez", "1__0", "1_", "0x_ff", "0b1_2", "1e", "1e+", "1e_3",
            "1e+x", "1e2ms", "1.0_", "1.2E-3z", "42ms",
        ] {
            let error = tokens(&format!("f {bad};")).unwrap_err();
            assert_eq!(error.range, 2..2 + bad.len(), "{bad}");
        }
        for (s, bad) in [("1e--3", "1e-"), ("1__0.5", "1__0"), ("0b1e+3", "0b1e")] {
            assert_eq!(tokens(s).unwrap_err().range, 0..bad.len(), "{s}");
        }
    }

    #[test]
    fn universes_use_the_exact_value_of_the_numeral() {
        let unit = include_str!("closed-identity.sigmal");
        let annotated = |n: &str| read(unit.replace("{ 0 }", &format!("{{ {n} }}")).as_bytes());
        assert_eq!(annotated("0x0_0").unwrap(), read(unit.as_bytes()).unwrap());
        assert_eq!(
            annotated("0.0e+1000").unwrap(),
            read(unit.as_bytes()).unwrap()
        );
        for (n, decimal) in [
            ("0b1", "1"),
            ("0o377", "255"),
            ("0x100", "256"),
            ("00_10.50e1", "105"),
            ("4294967296", "4294967296"),
            ("0xffffffffffffffff", "18446744073709551615"),
            ("18446744073709551616", "18446744073709551616"),
        ] {
            let term = read(format!("$ {{ {n} }}").as_bytes()).unwrap();
            assert_eq!(term, format!("reading [] (U {decimal})"));
        }
        for bad in ["1e-1000", "0o", "0x_0", "0__0", "0_", "00ms", "0b2", "0X0"] {
            let error = annotated(bad).unwrap_err();
            let start = unit.find("{ 0 }").unwrap() + 2;
            assert_eq!(error.range, start..start + bad.len());
        }
    }

    #[test]
    fn implicit_result_preserves_self_and_header_order() {
        // At the result the nearest slots are _, D (field), x (field),
        // y (header), x (header), D (self). Neither shadowing name is looked up again.
        let input = br"D = \ (x : $ { 0 }) (y : $ { 0 }) -> $ { 0 } = #{
            Make(x : x)(D : y)(_ : y -> y);
            Empty;
        }; D.Make";
        let parsed = read(input).unwrap();
        assert!(parsed.contains("(result (App (App (var 5) (var 4)) (var 3)))"));
        assert!(parsed.contains("(keyed \"Empty\" (result (App (App (var 2) (var 1)) (var 0))))"));
    }

    #[test]
    fn constructor_domains_see_the_fields_to_their_left() {
        let mut scope = vec![Slot::Local("A".into()), Slot::Local("F".into())];
        let input = "(x : A)(y : F x)";
        let ts = tokens(input).unwrap();
        let mut parser = Reader::new(&ts, input.len());
        assert_eq!(
            parser.binders(&mut scope).unwrap(),
            [Term::Var(1), Term::Var(1).app(Term::Var(0))]
        );
        assert!(parser.tokens.rest.is_empty());
    }

    #[test]
    fn grouped_products_keep_the_constructor_field_boundary() {
        let prefix = "U = #{ Z; }; ";
        let cases = [
            r"D = #{ K(f : U -> U)(x : U); }; D.K",
            r"D = #{ K : ((U -> U) -> U -> D); }; D.K",
            r"D = #{ K : (\ (f : U -> U) -> (U -> D)); }; D.K",
        ];
        let readings = cases.map(|s| read(format!("{prefix}{s}").as_bytes()).unwrap());
        assert_eq!(readings[0], readings[1]);
        assert_eq!(readings[0], readings[2]);
        assert!(readings[0].contains("(bind (Pi (var 2) (var 3)) (bind (var 3) (result (var 2))))"));
    }

    #[test]
    fn comments_separate_tokens_and_preserve_the_checked_input() {
        let plain = read(b"D = #{ Zero; }; D.Zero").unwrap();
        let annotated = "\u{feff}::: doc\u{2028}still doc\r\n\
            D::[[ ignore ]:: here ]]::= #{ Zero; }; D.:::[µ]::x]:::Zero::done";
        assert_eq!(read(annotated.as_bytes()).unwrap(), plain);

        let split = tokens("+::[]::+ Z::[]::ero").unwrap();
        let spellings: Vec<_> = split.iter().map(|t| t.text).collect();
        assert_eq!(spellings, ["+", "+", "Z", "ero"]);
    }

    #[test]
    fn errors_after_or_inside_comments_use_the_original_byte_range() {
        let bad_name = "\u{feff}D = #{ Z; }; ::[[µ\n🦀]]:: D.No";
        let error = read(bad_name.as_bytes()).unwrap_err();
        assert_eq!(error.range, bad_name.rfind("No").unwrap()..bad_name.len());

        for input in ["\u{feff}\u{feff}{}", "{}\u{feff}"] {
            let error = read(input.as_bytes()).unwrap_err();
            let start = input.rfind('\u{feff}').unwrap();
            assert_eq!(error.range, start..start + 3);
        }
        let comma = read(b"D = #{ Z, S; }; D.Z").unwrap_err();
        assert_eq!(comma.range, 8..9);

        let tail = "::[é]:::";
        let unit = format!("D = #{{ Z; }}; D.Z{tail}");
        let error = read(unit.as_bytes()).unwrap_err();
        assert_eq!(error.message, "unterminated block comment");
        assert_eq!(&unit[error.range], tail);

        let mut invalid = b"D = #{ Z; }; D.Z::".to_vec();
        invalid.push(0xff);
        let error = read(&invalid).unwrap_err();
        assert_eq!(error.message, "invalid UTF-8");
        assert_eq!(error.range, invalid.len() - 1..invalid.len());
    }

    #[test]
    fn missing_final_expression_uses_the_profile_constructor() {
        let empty = read(b"").unwrap();
        assert_eq!(read(b":: empty\n").unwrap(), empty);
        assert_eq!(read(b"{ }").unwrap(), empty);
        let source = "unit = #{ Only; }; test : unit = unit.Only;";
        let implicit = read(source.as_bytes()).unwrap();
        assert_eq!(implicit, read(format!("{source} {{}}").as_bytes()).unwrap());
        assert!(read(b"x : ${0} = ").is_err());
        assert!(read(b"(").is_err());
        assert!(read(b"::[ unfinished").is_err());
        let lambda = read(br"f = \ (unit : $ { 0 }) -> $ { 0 } = {};").unwrap();
        assert_eq!(lambda.matches("(profileUnit 1)").count(), 2);
    }

    #[test]
    fn braces_after_an_operator_or_a_projected_key() {
        for op in ["&", "#", "@", "$"] {
            let head = format!(r"{op} = \ (A : $ {{ 0 }}) -> $ {{ 0 }} = A; {op}");
            let grouped = read(format!("{head} ({{}})").as_bytes()).unwrap();
            assert!(grouped.contains("(App (var 0) (profileUnit 1))"));

            let field = format!("D = #{{ {op}; }}; D.{op}");
            let projected = read(format!("{field} ({{}})").as_bytes()).unwrap();
            for gap in ["", " ", "::[gap]::"] {
                let bare = format!("{head}{gap}{{}}");
                if op == "&" {
                    assert!(read(bare.as_bytes())
                        .unwrap()
                        .contains("(synthesize [] (end)"));
                } else {
                    assert!(read(bare.as_bytes()).is_err(), "{bare}");
                }
                let argument = format!("{head} {op}{gap}{{}}");
                if op == "&" {
                    assert!(read(argument.as_bytes()).unwrap().contains("(operand "));
                } else {
                    assert!(read(argument.as_bytes()).is_err(), "{argument}");
                }
                let applied = format!("{field}{gap}{{}}");
                let result = read(applied.as_bytes());
                if op == "@" {
                    assert_eq!(result.unwrap_err().range, field.len() - 1..field.len());
                } else {
                    assert_eq!(result.unwrap(), projected);
                }
            }
        }
    }

    #[test]
    fn quoted_names_keep_their_syntax_out_of_lookup() {
        let control = br"D = #{ K; }; f = \ (x : D) -> D = x; f D.K";
        let quoted = br"`D` = #{ K; }; `->` = \ (`_` : D) -> `D` = `_`; `->` D.`\u{4b}`";
        assert_eq!(read(quoted).unwrap(), read(control).unwrap());
        let at = read(br"`@` = #{}; `@`{}").unwrap();
        assert!(at.ends_with("(App (var 0) (profileUnit 1))"));
        let source = include_str!("quoted-constructors.sigmal");
        let emitted = read(source.as_bytes()).unwrap();
        assert_eq!(emitted.lines().count(), 1);
        assert!(emitted.ends_with("(var 2)"));
        for (key, slot) in [("`é`", 3), ("``", 1), (r#"`\01"\\\n::`"#, 0)] {
            let unit = source.replace(r"`\u{65}\u{301}`", key);
            assert!(read(unit.as_bytes())
                .unwrap()
                .ends_with(&format!("(var {slot})")));
        }
    }

    #[test]
    fn backticks_delimit_names_without_whitespace() {
        let mut names = Vec::new();
        let tokens = proof_tokens("x`->`y", &mut names).unwrap();
        assert_eq!(
            tokens.iter().map(|t| t.key()).collect::<Vec<_>>(),
            ["x", "->", "y"]
        );

        let tokens = proof_tokens("`a\r\n::x``a\\n::x``\\\\n`", &mut names).unwrap();
        assert_eq!(
            tokens.iter().map(|t| t.key()).collect::<Vec<_>>(),
            ["a\r\n::x", "a\n::x", r"\n"]
        );
    }

    #[test]
    fn quoted_errors_keep_original_byte_ranges() {
        for (s, bad) in [
            (r"D = #{ K; `\u{4b}`; };", r"`\u{4b}`"),
            (r"D = #{}; `D` = #{};", "`D`"),
            (r"D = #{ `é`; }; D.`e\u{301}`", r"`e\u{301}`"),
            (r"`\u{d800}` = #{};", r"`\u{d800}"),
            ("`é\n::z", "`é\n::z"),
        ] {
            let err = read(s.as_bytes()).unwrap_err();
            assert_eq!(&s[err.range], bad);
        }
    }

    #[test]
    fn maximal_symbol_runs_keep_their_grammatical_roles() {
        let ts = tokens("D=#{ C; }; A->$ { 0 }").unwrap();
        let runs: Vec<_> = ts
            .iter()
            .filter(|t| matches!(t.text, "=#" | "->$"))
            .collect();
        assert_eq!(runs.len(), 2);
        assert_eq!(runs[0].start, 1);
        assert_eq!(runs[1].start, 12);
        for bad in [
            "D=#{ C; }; D.C",
            r"D = \ (A : $ { 0 })->$ { 0 } = #{ C; }; D.C",
        ] {
            assert!(read(bad.as_bytes()).is_err());
        }
        let compact = br"U= #{ Z; }; D=\ (t:U)-> $ { 0 }= #{ K(t:U); }; D.K";
        let spaced = br"U = #{ Z; }; D = \ (t : U) -> $ { 0 } = #{ K(t : U); }; D.K";
        assert_eq!(read(compact).unwrap(), read(spaced).unwrap());
        let named = read(b"D = #{ =#; ->$; }; D.=#").unwrap();
        assert!(named.contains("(keyed \"=#\" (result (var 0)))"));
        assert!(named.ends_with("(var 1)"));
    }
}

#[cfg(test)]
mod replay_tests {
    use super::replay::{check, Endpoint::*, Failure::*};

    const SOURCE: &str = include_str!("closed-identity.sigmal");

    #[test]
    fn the_claim_uses_decoded_constructor_keys() {
        let run = |unit: &str| check(unit.as_bytes(), Zero, 1024);
        let quoted = SOURCE
            .replacen("Zero", r"`\u{5a}ero`", 1)
            .replace("identity", "`λ`");
        assert_eq!(run(&quoted).unwrap(), run(SOURCE).unwrap());
        assert_eq!(run(&SOURCE.replace("Zero", "`Zero `")), Err(Declarations));
    }

    #[test]
    fn incomplete_checks_can_finish_either_way() {
        let bad = SOURCE.replace(") Unary.Zero =", ") (Unary.Next Unary.Zero) =");
        for source in [SOURCE, &bad] {
            let run = |n| check(source.as_bytes(), Zero, n);
            let answer = run(1024);
            if source == SOURCE {
                assert!(answer.is_ok());
            } else {
                assert_eq!(answer, Err(IllTyped));
            }
            let first = (0..=1024).find(|n| run(*n) != Err(Incomplete)).unwrap();
            assert!(first > 0);
            assert_eq!(run(first), answer);
            assert_eq!(run(first + 1), answer);
        }
        assert_eq!(check(SOURCE.as_bytes(), Successor, 1024), Err(WrongClaim));
    }

    #[test]
    fn guard_the_fragment_before_checking() {
        assert_eq!(check(&[0xff], Zero, 1024), Err(InvalidUtf8));
        assert_eq!(
            check(
                SOURCE.trim_end().strip_suffix("proof").unwrap().as_bytes(),
                Zero,
                1024
            ),
            Err(Unsupported)
        );
        assert_eq!(check(&[0xff; 513], Zero, u32::MAX), Err(InvalidUtf8));
        assert_eq!(
            check(format!("{SOURCE:513}").as_bytes(), Zero, u32::MAX),
            Err(FixtureLimit)
        );
        assert_eq!(check(&[b'('; 161], Zero, u32::MAX), Err(FixtureLimit));

        let big = SOURCE.replace("proof :", concat!(
            r"twice = \ (f : Unary -> Unary) (x : Unary) -> Unary = f (f x); ",
            "x : Unary = twice (twice (twice (twice (twice (twice Unary.Next))))) Unary.Zero; proof :"
        ));
        assert_eq!(check(big.as_bytes(), Zero, 256), Err(Incomplete));
        assert_eq!(check(big.as_bytes(), Zero, u32::MAX), Err(FixtureLimit));
    }

    #[test]
    fn inline_functions_and_annotation_boundaries() {
        let unit = include_str!("lambda-proof.sigmal");
        let run = |s: &str| check(s.as_bytes(), Zero, 1024);
        let call = r"atZero \ (x : Unary) -> Unary = x";
        let grouped = r"atZero (\ (x : Unary) -> Unary = x)";
        assert_eq!(
            run(unit).unwrap(),
            run(&unit.replace(call, grouped)).unwrap()
        );
        let wrapped = unit
            .replace("atZero = \\", "atZero = (\\")
            .replace("f Unary.Zero;", "f Unary.Zero);");
        assert_eq!(run(unit).unwrap(), run(&wrapped).unwrap());
        let apply = r"apply = \ (f : Unary -> Unary) (y : Unary) -> Unary = f y;";
        let example = unit.replace("n : Unary =", &format!("{apply} n : Unary ="));
        let arg = r"\ (x : Unary) -> Unary = x";
        assert!(run(&example.replace(call, &format!("apply ({arg}) Unary.Zero"))).is_ok());
        assert_eq!(
            run(&example.replace(call, &format!("apply {arg} Unary.Zero"))),
            Err(IllTyped)
        );

        let add = |s| run(&unit.replace("n : Unary =", &format!("{s} n : Unary =")));
        let scope = unit.replace(
            &format!("n : Unary = {call};"),
            r"y : Unary = Unary.Zero;
            U = \ (_ : $ { 0 }) -> $ { 0 } = Unary;
            read = \ (_ : Unary) -> U \ (y : Unary) -> Unary = y;
            n : Unary = read (Unary.Next y);",
        );
        run(&scope).unwrap();
        assert_eq!(
            run(&scope.replace("read = \\ (_", "read = \\ (y")),
            Err(IllTyped)
        );
        assert!(add(r"T = \ (_ : Unary -> Unary) -> $ { 0 } = Unary;
            value : T (\ (x : Unary) -> Unary = x) = Unary.Zero;")
        .is_ok());
        assert_eq!(
            add(r"bad : Unary = (\ (_ : Unary) -> Unary = Unary.Zero) Unary;"),
            Err(IllTyped)
        );
    }

    #[test]
    fn a_constructor_can_compute_with_earlier_definitions() {
        use super::{parse, replay::check_at, Term::Var as v};

        // Before the final let: Wrap, Box, N, Next, Zero, Unary, I.
        let source = include_str!("ordered-family.sigmal");
        let run = |s: &str, claim| check_at(&parse(s.as_bytes()).unwrap(), &claim, 1024);
        let boxed = || v(1).app(v(5));
        assert_eq!(
            check_at(&parse(source.as_bytes()).unwrap(), &boxed(), 0),
            Err(Incomplete)
        );
        assert_eq!(run(source, boxed()), Ok(()));
        assert_eq!(run(source, v(1).app(v(2))), Ok(()));
        assert_eq!(run(source, v(5)), Err(WrongClaim));
        assert_eq!(
            run(&source.replace("= T;", "= T -> T;"), boxed()),
            Err(EscapingIndex)
        );
        assert_eq!(
            run(&source.replace("N : $ { 0 }", "N : $ { 1 }"), boxed()),
            Err(IllTyped)
        );
        let error = |s: String| parse(s.as_bytes()).err().unwrap().message;
        assert_eq!(error(source.replace("I A", "z A")), "unknown name z");
        assert_eq!(
            error(source.replace("Box =", "N =")),
            "duplicate unit binding N"
        );

        let extra = SOURCE.replace("Same =", "N : $ { 0 } = Unary; Same =");
        assert_eq!(check(extra.as_bytes(), Zero, 1024), Err(Declarations));
    }

    #[test]
    fn qualification_stops_before_the_first_index() {
        use super::{parse, read, replay::check_at, Term::Var as v};
        // Mark, Indexed, Mark, Fixed, Next, Zero, Unary.
        let source = include_str!("qualified-constructors.sigmal");
        let run = |s: &str| {
            check_at(
                &parse(s.as_bytes()).unwrap(),
                &v(1).app(v(6)).app(v(5)),
                1024,
            )
        };
        let plain = source
            .replace("(Fixed Unary z).Mark", "Fixed.Mark Unary z")
            .replace("J.Mark z", "Indexed.Mark Unary z");
        let emitted = read(plain.as_bytes()).unwrap();
        for call in ["J.Mark z", "(J).Mark z", "(Indexed Unary).Mark z"] {
            let s = source.replace("J.Mark z", call);
            assert_eq!(read(s.as_bytes()).unwrap(), emitted);
            assert_eq!(run(&s), Ok(()));
        }
        for call in [
            "(Indexed Unary z).Mark",
            "(J z).Mark",
            "K : $ { 0 } = J z; K.Mark",
            "unused : Indexed Unary z = (J z).Mark; J.Mark z",
        ] {
            let s = source.replace("J.Mark z", call);
            let error = read(s.as_bytes()).unwrap_err();
            let start = source.find("J.Mark z").unwrap() + call.find(".Mark").unwrap() + 1;
            assert_eq!(error.range, start..start + 4);
            assert_eq!(run(&s), Err(IllTyped));
        }
        let wrong_alias = source.replace("J : Unary -> $ { 0 }", "J : Unary -> $ { 1 }");
        assert_eq!(run(&wrong_alias), Err(IllTyped));
    }

    #[test]
    fn projections_keep_the_family_and_its_parameter_prefix() {
        use super::{parse, read, replay::check_at, Term::Var as v};
        let source = include_str!("projected-constructors.sigmal");
        let call = |s: &str| source.replace("api.indexed.Mark api.z", s);
        let run = |s: &str| {
            check_at(
                &parse(s.as_bytes()).unwrap(),
                &v(1).app(v(6)).app(v(5)),
                1024,
            )
        };
        let plain = read(source.as_bytes()).unwrap();
        for s in [
            source.to_owned(),
            call(r"api . `\u{69}ndexed` . Mark api.z"),
            call("F = api.indexed; F.Mark api.z"),
            call(
                r"f = \ (Indexed : Unary) -> api.indexed Indexed = api.indexed.Mark Indexed; f api.z",
            ),
            source.replace("indexed = Indexed Unary", "A = Unary; indexed = Indexed A"),
            source.replace("z = Unary.Zero;", "z = Unary.Zero"),
            source.replace(
                "indexed = Indexed Unary",
                r"indexed = (\ (A : $ { 0 }) -> (A -> $ { 0 }) = Indexed A) Unary",
            ),
            source.replace(
                "indexed = Indexed Unary",
                r"pick = \ (A : $ { 0 }) -> (A -> $ { 0 }) = Indexed A; indexed = pick Unary",
            ),
        ] {
            assert_eq!(run(&s), Ok(()), "{s}");
        }
        assert_eq!(
            read(call("(api.indexed).Mark api.z").as_bytes()).unwrap(),
            plain
        );

        for s in [
            call("(api.indexed api.z).Mark"),
            source.replace(
                "fixed = Fixed Unary; indexed = Indexed Unary",
                "fixed = Indexed Unary; indexed = Fixed Unary",
            ),
        ] {
            assert_eq!(run(&s), Err(IllTyped));
            let error = read(s.as_bytes()).unwrap_err();
            assert_eq!(&s[error.range], "Mark");
        }
    }

    #[test]
    fn fields_are_local_to_the_literal_and_all_must_check() {
        use super::read;
        let source = "U = #{ Z; }; api = &{ T = U; z = T.Z; }; api.z";
        let replace = |s: &str| source.replace("api.z", s);
        let original = read(source.as_bytes()).unwrap();
        assert_eq!(
            original,
            read(b"U = #{ Z; }; T : $ { 0 } = U; z : U = T.Z; z").unwrap()
        );
        assert!(read(replace("z = U.Z; api.z").as_bytes()).is_ok());
        let shadowed = b"U = #{ Z; }; V = #{ Z; }; T = U; api = &{ T = V; z = T.Z; }; api.z";
        let explicit = b"U = #{ Z; }; V = #{ Z; }; T = U; X = V; z = V.Z; z";
        assert_eq!(read(shadowed).unwrap(), read(explicit).unwrap());
        for (s, key) in [
            (replace("z"), "z"),
            (replace("api.Missing"), "Missing"),
            (
                String::from("U = #{ Z; }; api = &{ bad = U.Z U; }; U.Z"),
                "bad",
            ),
            (
                String::from("U = #{ Z; }; api = &{ T = U; z = T.Z; }; V = #{ K : U; }; U.Z"),
                "V",
            ),
            (replace(r"f = \ (api : U) -> U = api.z; api.z"), "z"),
            (
                source.replace("z = T.Z;", r"z = T.Z; `\u{7a}` = U.Z;"),
                r"`\u{7a}`",
            ),
            (source.replace("T = U; z = T.Z;", "z = T.Z; T = U;"), "T"),
            (source.replace("z = T.Z;", "z = T.Z; bad = U.Z U;"), "bad"),
            (source.replace("api.z", "bad = U.Z U; api.z"), "bad"),
        ] {
            let error = read(s.as_bytes()).unwrap_err();
            assert_eq!(&s[error.range], key, "{s}");
        }
    }

    #[test]
    fn empty_records_keep_their_binding_and_their_empty_key_table() {
        use super::read;
        let source = include_str!("empty-record.sigmal");
        let raw = read(source.as_bytes()).unwrap();
        assert!(raw.starts_with("recordReading (let open Prefix in []) [] "));
        assert_eq!(raw.matches("(pack (var 0) [] (end)").count(), 2);
        assert_eq!(read(b"&{}").unwrap(), read(b"r = &{}; r").unwrap());
        assert_ne!(read(b"&{}").unwrap(), read(b"{}").unwrap());
        assert_eq!(read(b"r = &{};").unwrap(), read(b"r = &{}; {}").unwrap());
        assert_eq!(read(b"r = (&{}); r").unwrap(), read(b"&{}").unwrap());
        let bad = r"f = \ (T : $ { 0 }) -> $ { 0 } = T; x = f &{} : T; x";
        assert_eq!(&bad[read(bad.as_bytes()).unwrap_err().range], ":");
        let late = "R : $ { 0 } = &{}; D = #{ K; }; D.K";
        assert_eq!(&late[read(late.as_bytes()).unwrap_err().range], "D");
    }

    #[test]
    fn grouping_preserves_the_context_of_an_empty_record() {
        use super::read;
        for (plain, grouped) in [
            ("x : &{} = &{}; x", "x : (&{}) = ((&{})); x"),
            ("R = &{ f : &{}; }; R", "R = &{ f : (&{}); }; R"),
            ("T = &{} -> &{}; T", "T = ((&{}) -> ((&{}))); T"),
            (
                r"id = \ (x : &{}) -> &{} = x; id &{}",
                r"id = \ (x : (&{})) -> (&{}) = x; id (&{})",
            ),
            (
                r"F = \ (A : $ { 0 }) -> $ { 0 } = A; F (&{} -> &{})",
                r"F = \ (A : $ { 0 }) -> $ { 0 } = A; F ((&{} -> &{}))",
            ),
        ] {
            assert_eq!(
                read(plain.as_bytes()).unwrap(),
                read(grouped.as_bytes()).unwrap(),
                "{grouped}"
            );
        }
        for bad in ["&{} {}", "(&{ x = &{}; }).x", "r = (&{ x = &{}; }).x; r"] {
            assert!(read(bad.as_bytes()).is_err(), "{bad}");
        }
        assert_eq!(
            read(b"&{ x = (&{}); }").unwrap(),
            read(b"&{ x = &{}; }").unwrap()
        );
        let call = r"F = \ (A : $ { 0 }) -> $ { 0 } = A; F (&{}) -> &{}";
        assert!(read(call.as_bytes())
            .unwrap_err()
            .message
            .contains("in products"));
    }

    #[test]
    fn a_returned_record_is_checked_under_the_function_parameters() {
        use super::read;
        let s = include_str!("return-factory.sigmal");
        let raw = read(s.as_bytes()).unwrap();
        assert!(raw.contains("(returning (bind (U 0) (result (App (var 1) (var 0))))"));
        assert_eq!(raw.matches("(App (var 0) (var 6))").count(), 1);
        assert!(raw.contains("(Get on 1 (var 0))"));
        let grouped = s
            .replace("= &{\n    F =", "= ((&{\n    F =")
            .replace("\n};\napi", "\n}));\napi");
        assert_ne!(grouped, s);
        assert_eq!(read(grouped.as_bytes()).unwrap(), raw);
        for (bad, key) in [
            (s.replace("F = Indexed A;", "F = Indexed A; F = A;"), "F"),
            (s.replace("F = Indexed A;", "F = make;"), "make"),
            (s.replace("api = factory Unary;", "api = factory A;"), "A"),
        ] {
            assert_eq!(&bad[read(bad.as_bytes()).unwrap_err().range], key);
        }
    }

    #[test]
    fn returning_an_empty_record_preserves_grouping() {
        use super::read;
        for result in ["&{}", "$ { 0 }"] {
            let s = format!(r"f = \ (x : &{{}}) -> {result} = &{{}}; f &{{}}");
            let raw = read(s.as_bytes()).unwrap();
            assert!(raw.contains("(returning "));
            assert_eq!(
                read(s.replace("= &{};", "= (&{});").as_bytes()).unwrap(),
                raw
            );
        }
    }

    #[test]
    fn an_inline_record_keeps_the_callers_scope() {
        use super::read;
        let source = include_str!("inline-factory.sigmal");
        let raw = read(source.as_bytes()).unwrap();
        let fields = "&{ F = Indexed Unary; make = Indexed.Mark Unary; }";
        let grouped = source.replace(fields, &format!("(({fields}))"));
        assert_ne!(source, grouped);
        assert_eq!(read(grouped.as_bytes()).unwrap(), raw);
        assert!(raw.contains("(operand (call (finish (var 0))"));
        for (bad, name) in [
            ("&{ F = Indexed Unary; F = Indexed Unary; }", "F"),
            ("&{ F = make; make = Indexed.Mark Unary; }", "make"),
            (
                "&{ F = Indexed Unary; make = Indexed.Mark Unary; } make",
                "make",
            ),
        ] {
            let text = source.replace(fields, bad);
            assert_eq!(&text[read(text.as_bytes()).unwrap_err().range], name);
        }
        for bad in [
            "f = $ { 0 }; x : f &{} = &{}; x",
            "f = $ { 0 }; f &{} -> $ { 1 }",
            "f = $ { 0 }; f ((&{})",
        ] {
            assert!(read(bad.as_bytes()).is_err(), "{bad}");
        }
    }

    #[test]
    fn a_projection_reuses_the_bound_call_result() {
        use super::read;
        let prefix = r"R = &{ x : $ { 0 }; }; keep = \ (r : R) -> R = r; E : $ { 0 } = &{};";
        for end in [
            "p = keep &{ x = E; }; p.x",
            "&{ p = keep &{ x = E; }; q = p.x; }",
        ] {
            let raw = read(format!("{prefix} {end}").as_bytes()).unwrap();
            assert_eq!(raw.matches("(operand ").count(), 1);
            assert!(raw.contains("(Get on 0 (var 0))"));
        }
        let nested = r"U = #{ Z; }; R = &{ x : U; }; B = &{ i : R; }; f = \ (r : R) -> B = &{ i = r; }; p = (f &{ x = U.Z; }).i; p.x";
        let raw = read(nested.as_bytes()).unwrap();
        assert_eq!(raw.matches("(operand ").count(), 1);
        assert!(raw.contains("(Get on 0 (var 0))"));
    }

    #[test]
    fn a_returned_literal_synthesizes_a_record() {
        use super::{parse, read, replay::check_at, Term::Var};
        let source = include_str!("record-inference.sigmal");
        let raw = read(source.as_bytes()).unwrap();
        assert!(raw.contains("(synthesize (0 ∷ 1 ∷ [])"));
        for equivalent in [
            source.replace("r = ", "").replace("};\nr\n", "}\n"),
            source.replace("\nr\n", "\n(`\\u{72}`)\n"),
        ] {
            assert_eq!(read(equivalent.as_bytes()).unwrap(), raw);
        }
        let tail = |end: &str| source.replace("\nr\n", &format!("\n{end}\n"));
        let direct = parse(tail("r.f Unary.Zero").as_bytes()).unwrap();
        assert_eq!(check_at(&direct, &Var(2), 1024), Ok(()));
        let shadow = tail(r"id = \ (r : Unary) -> Unary = r; r.f");
        assert!(read(shadow.as_bytes()).unwrap().starts_with("reading "));
        let repack = tail("&{ A = r.A; f = r.f; }");
        assert_eq!(
            read(repack.as_bytes())
                .unwrap()
                .matches("(synthesize ")
                .count(),
            2
        );
        let alias = tail("x = r; x");
        assert!(read(alias.as_bytes())
            .unwrap()
            .contains("(inferLocal (var 0)"));
    }

    #[test]
    fn whole_record_limits_point_to_the_conflicting_use() {
        use super::read;
        let source = include_str!("record-inference.sigmal");
        let tail = |end: &str| source.replace("\nr\n", &format!("\n{end}\n"));
        let projected = tail("r.absent");
        let missing = read(projected.as_bytes()).unwrap_err();
        assert_eq!(&projected[missing.range], "absent");
        for (s, key) in [
            (
                source.replace("r = ", "N = Unary; Other = #{ K; }; r = "),
                "N",
            ),
            (
                tail(r"v : Unary = ((\ (X : $ { 0 }) -> $ { 0 } = X) Unary).Zero; r"),
                "Zero",
            ),
        ] {
            let error = read(s.as_bytes()).unwrap_err();
            assert_eq!(&s[error.range], key, "{s}");
        }
        let chain = tail("v : Unary = r.A.Zero; r");
        assert_eq!(
            read(chain.as_bytes()).unwrap(),
            read(tail("v : Unary = Unary.Zero; r").as_bytes()).unwrap()
        );
        for s in [
            tail("x = r; f"),
            source.replace("f =", "A ="),
            source.replace("A = Unary;", "A = f;"),
        ] {
            assert!(read(s.as_bytes()).is_err(), "{s}");
        }
    }

    #[test]
    fn a_whole_record_keeps_its_fields_under_the_parameter() {
        use super::{parse, read, replay::check_at, Term::Var};
        let source = include_str!("record-factory.sigmal");
        let raw = read(source.as_bytes()).unwrap();
        assert!(raw.starts_with("recordReading "));
        assert!(raw.contains(r#"("F" ∷ "make" ∷ [])"#));
        assert!(raw.contains("(App (Get on 1 (var 1)) (var 0))"));
        let quoted = source.replace("p.make", r"p . `m\u{61}ke`");
        assert_eq!(read(quoted.as_bytes()).unwrap(), raw);
        let returned = source.replace(
            "build Unary api Unary.Zero",
            r"keep = \ (p : Factory Unary) -> Factory Unary = p;
              r : Factory Unary = keep api; r.make Unary.Zero",
        );
        assert!(read(returned.as_bytes())
            .unwrap()
            .contains("(finish (App (Get on 1 (var 0))"));
        // The function-only Rust checker must never certify the Agda-only fragment.
        let claim = Var(1).app(Var(4)).app(Var(3));
        assert_eq!(
            check_at(&parse(source.as_bytes()).unwrap(), &claim, 1024),
            Err(Unsupported)
        );
        for v in ["v = api;", "v : Factory Unary = api;"] {
            let end = |s: &str| source.replace("build Unary api Unary.Zero", &format!("{v} {s}"));
            assert_eq!(
                read(end("v.F.Mark").as_bytes()).unwrap(),
                read(end("Indexed.Mark Unary").as_bytes()).unwrap()
            );
        }
        for s in [
            source.replace("p.make x", "x.Mark x"),
            source.replace("make :", r"`\u{46}` :"),
            source.replace("make =", r"`\u{46}` ="),
            source.replace("F : A ->", "F : F ->"),
            source.replace("api :", "D = #{ K; }; api :"),
            source.replace("build Unary api Unary.Zero", "make"),
        ] {
            assert!(read(s.as_bytes()).is_err(), "{s}");
        }
    }

    #[test]
    fn nested_fields_keep_each_enclosing_scope() {
        let source = include_str!("nested-factory.sigmal").replace(
            "kit = &{ A = Unary; F = Indexed A; };\nbox = &{ tools = kit; };",
            "box = &{ T = Unary; kit = &{ A = T; F = Indexed A; }; tools = kit; };",
        );
        let expand = |s: &str| super::read(s.as_bytes()).unwrap();
        let direct = |s: &str, arg: &str| {
            s.replace("box.tools.A.Zero", "Unary.Zero")
                .replace("box.tools.F.Mark", &format!("Indexed.Mark {arg}"))
        };
        assert_eq!(expand(&source), expand(&direct(&source, "box.kit.A")));
        let captured = source.replace("Indexed A;", "Indexed T;");
        assert_eq!(expand(&captured), expand(&direct(&captured, "box.T")));

        let later = include_str!("nested-initializer.sigmal").replace("A = Unary;", "A = T;");
        let err = super::read(later.as_bytes()).unwrap_err();
        assert_eq!(&later[err.range], "T");
    }

    #[test]
    fn project_an_earlier_record_field_in_a_later_type() {
        let source = include_str!("forward-initializer.sigmal");
        let reading = super::read(source.as_bytes()).unwrap();
        assert!(reading.contains("(RCons on 3 (Get on 0 (var 0))"));
        assert!(reading.contains("(3 ∷ 2 ∷ []) ((nested [] (end)) within"));
        let named = "Info : $ { 1 } = &{ T : $ { 0 }; }; \
                     r : &{ a : $ { 0 }; p : Info; v : p.T; } = \
                         &{ v = &{}; p = &{ T = &{}; }; a = &{}; }; r.v";
        assert!(super::read(named.as_bytes())
            .unwrap()
            .contains("(Get on 0 (var 0))"));
        let shadow = named.replace("a :", "Info :");
        let error = super::read(shadow.as_bytes()).unwrap_err();
        assert_eq!(&shadow[error.range], "T");

        // A declaration does not bring later keys into an initializer's scope.
        let premature = source.replace("x = &{};", "x = info.value;");
        let error = super::read(premature.as_bytes()).unwrap_err();
        assert_eq!(&premature[error.range], "info");
    }

    #[test]
    fn a_nested_qualifier_keeps_the_original_field_scope() {
        use super::read;
        let source = include_str!("nested-factory.sigmal");
        let expand = |s: &str| read(s.as_bytes()).unwrap();
        let raw = expand(source);
        assert_eq!(
            raw,
            expand(
                &source
                    .replace("box.tools.A.Zero", "Unary.Zero")
                    .replace("box.tools.F.Mark", "Indexed.Mark kit.A")
            )
        );
        assert_eq!(
            raw,
            expand(&source.replace("box.tools.F.Mark", r"(box . `t\u{6f}ols` . F).Mark"))
        );
        let with_record = source.replace(
            "kit = &{ A = Unary; F = Indexed A; };",
            r"get = \ (p : &{ T : $ { 0 }; U : $ { 0 }; }) -> $ { 0 } = p.U;
              kit = &{ A = Unary; F = Indexed (get &{ T = A; U = T; }); };",
        );
        let explicit = with_record.replace(
            "box.tools.F.Mark z",
            "Indexed.Mark (get &{ T = kit.A; U = T; }) z",
        );
        assert_eq!(expand(&with_record), expand(&explicit));
        let inside = r"((\ (T : $ { 0 }) -> $ { 0 } = A) A)";
        let under_binder = source.replace("F = Indexed A", &format!("F = Indexed {inside}"));
        let outside = r"((\ (T : $ { 0 }) -> $ { 0 } = kit.A) kit.A)";
        assert_eq!(
            expand(&under_binder),
            expand(&under_binder.replace("box.tools.F.Mark", &format!("Indexed.Mark {outside}")))
        );
        for (path, direct) in [
            (
                "t = box.tools; via = t.F; via.Mark z",
                "t = box.tools; via = t.F; Indexed.Mark kit.A z",
            ),
            (
                r"\ (A : Unary) -> box.tools.F A = box.tools.F.Mark A",
                r"\ (A : Unary) -> box.tools.F A = Indexed.Mark kit.A A",
            ),
        ] {
            let (prefix, _) = source.split_once("\nv : ").unwrap();
            let tail = |s: &str| format!("{prefix}\n{s}");
            assert_eq!(expand(&tail(path)), expand(&tail(direct)));
        }
        for (body, key) in [
            ("(box.tools.F z).Mark", "Mark"),
            ("box.tools.F.Absent", "Absent"),
        ] {
            let bad = source.replace("box.tools.F.Mark z", body);
            let error = read(bad.as_bytes()).unwrap_err();
            assert_eq!(&bad[error.range], key);
        }
    }

    #[test]
    fn a_projected_witness_keeps_the_requested_family() {
        let unit = SOURCE
            .replace("proof :", "api = &{ F = Same Unary Unary.Zero; }; proof :")
            .replace("Same.Refl Unary Unary.Zero;", "api.F.Refl;");
        assert!(check(unit.as_bytes(), Zero, 1024).is_ok());
        assert_eq!(check(unit.as_bytes(), Successor, 1024), Err(WrongClaim));
        let bad = unit.replace(
            "F = Same Unary Unary.Zero",
            "F = Same Unary (Unary.Next Unary.Zero)",
        );
        assert_eq!(check(bad.as_bytes(), Zero, 1024), Err(IllTyped));
    }

    #[test]
    fn qualifiers_retain_their_original_bindings() {
        use super::{parse, read, replay::check_at, Term::Var as v};
        let source = include_str!("qualified-constructors.sigmal");
        let call = |s: &str| source.replace("J.Mark z", s);
        let shadow = call(
            r"K : Unary -> $ { 0 } = J;
            make = \ (Unary : Unary) -> J Unary = K.Mark Unary;
            make z",
        );
        let claim = v(1).app(v(6)).app(v(5));
        assert_eq!(
            check_at(&parse(shadow.as_bytes()).unwrap(), &claim, 1024),
            Ok(())
        );
        let arg = call(r"f = \ (_ : Fixed Unary z) -> J z = J.Mark z; f (Fixed Unary z).Mark");
        assert_eq!(
            check_at(&parse(arg.as_bytes()).unwrap(), &claim, 1024),
            Ok(())
        );
        let alias = include_str!("ordered-family.sigmal");
        assert_eq!(
            read(alias.as_bytes()).unwrap(),
            read(alias.replace("N.Zero", "(Unary).Zero").as_bytes()).unwrap()
        );
        for s in [
            r"bad = \ (J : $ { 0 }) -> $ { 0 } = J.Mark; J.Mark z",
            "(Unary.Zero).Zero",
            "(Fixed Unary z).Unknown",
        ] {
            assert!(read(call(s).as_bytes()).is_err());
        }
    }

    #[test]
    fn diagnose_an_index_before_checking_the_next_family() {
        let source = r"Unary = #{ Zero; Next : Unary -> Unary; };
            At = \ (i : Unary) -> $ { 0 } = #{ Here : At Unary.Zero; };
            bad : At Unary.Zero = (At Unary.Zero).Here;
            Box = \ (A : $ { 0 }) -> $ { 0 } = #{ Wrap(x : A); };
            (Box Unary).Wrap Unary.Zero";
        let error = super::read(source.as_bytes()).unwrap_err();
        assert_eq!(&source[error.range], "Here");
        assert!(error.message.contains("index"));
    }

    #[test]
    fn a_computed_receiver_is_checked_before_selecting_the_constructor() {
        use super::{parse, read, replay::check_at, Term::Var as v};
        // Mark, Indexed, Next, Zero, Unary.
        let s = include_str!("computed-receiver.sigmal");
        let run = |t: &str| {
            check_at(
                &parse(t.as_bytes()).unwrap(),
                &v(1).app(v(4)).app(v(3)),
                1024,
            )
        };
        assert_eq!(run(s), Ok(()));
        let output = read(s.as_bytes()).unwrap();
        // Keep the ignored argument and shift Mark and Unary under the extra let.
        assert!(
            output.contains("(Let (Pi (var 6) (U 0)) (App (var 1) (var 0)) (App (var 3) (var 7)))")
        );
        let partial = s
            .replace(
                "(Unary -> $ { 0 }) = Indexed Unary;",
                r"(\ (A : $ { 0 }) -> A -> $ { 0 }) = Indexed;",
            )
            .replace(".Mark n", ".Mark Unary n");
        assert_eq!(run(&partial), Ok(()));
        assert_eq!(run(&s.replace(".Mark", ".`\\u{4d}ark`")), Ok(()));
        let alias = s
            .replace("put =", "J : Unary -> $ { 0 } = choose Unary.Zero; put =")
            .replace("(choose n).Mark", "J.Mark");
        assert_eq!(run(&alias), Ok(()));
        assert_eq!(run(&alias.replace("J.Mark n", "(J n).Mark")), Err(IllTyped));
        let later = s.replace(
            "put Unary.Zero",
            "unused : $ { 0 } = $ { 0 }; put Unary.Zero",
        );
        assert!(read(later.as_bytes()).is_ok());
        assert_eq!(run(&later), Err(IllTyped));
        for bad in [
            s.replace("(choose n)", "(choose Unary)"),
            s.replace("Mark n", "Missing n"),
            s.replace("choose n).Mark n", "choose n n).Mark"),
            s.replace("= Indexed Unary;", r"= \ (x : Unary) -> $ { 0 } = Indexed Unary x;"),
            s.replace("put =", r"other = \ (choose : Unary -> Unary -> $ { 0 }) (n : Unary) -> Indexed Unary n = (choose n).Mark n; put ="),
        ] {
            assert_eq!(run(&bad), Err(IllTyped), "{bad}");
            let error = read(bad.as_bytes()).unwrap_err();
            assert!(matches!(&bad[error.range], "Mark" | "Missing"));
        }
    }

    #[test]
    fn report_the_binding_or_selection_that_failed() {
        let s = include_str!("computed-receiver.sigmal");
        for (source, key) in [
            (
                s.replace("put =", "unused : $ { 0 } = $ { 0 }; put ="),
                "unused",
            ),
            (
                s.replace("put Unary.Zero", "Other = #{ K : Unary; }; put Unary.Zero"),
                "Other",
            ),
            (
                s.replace("put Unary.Zero", "(choose Unary.Zero).Absent Unary.Zero"),
                "Absent",
            ),
        ] {
            let err = super::read(source.as_bytes()).unwrap_err();
            assert_eq!(&source[err.range], key);
        }
    }

    #[test]
    fn copying_a_computed_argument_rechecks_it_under_the_new_binder() {
        let s = r"Unary = #{ Zero; };
            choose = \ (_ : Unary) -> $ { 0 } = Unary;
            F = \ (x : Unary) -> $ { 0 } = #{ Box; };
            B : $ { 0 } = F (choose Unary.Zero).Zero;
            piece = \ (choose : Unary) -> B = B.Box;
            piece Unary.Zero";
        let output = super::read(s.as_bytes()).unwrap();
        // The original uses choose at slot 2. Its copy crosses B and the shadowing binder.
        assert!(output.contains("(App (var 2) (var 3))"));
        assert!(output.contains("(App (var 4) (var 5))"));
    }

    #[test]
    fn computed_parameters_preserve_bound_arguments() {
        use super::{
            parse,
            replay::check_at,
            Header,
            Term::{self, Var as v},
        };
        let unit = parse(
            br"Unary = #{ Zero; Next : Unary -> Unary; };
            F = \ (f : Unary -> Unary) -> $ { 0 } = #{ K; };
            pick = \ (n : Unary) -> $ { 0 } = F (\ (_ : Unary) -> Unary = n);
            piece = \ (n : Unary) -> F (\ (_ : Unary) -> Unary = n) = (pick n).K;
            piece Unary.Zero",
        )
        .unwrap();
        // K, F, Next, Zero, Unary. The lambda body crosses one more binder.
        let constant = |body| {
            Term::Lam(
                Box::new(Header {
                    domains: vec![v(4)],
                    result: v(5),
                }),
                Box::new(body),
            )
        };
        assert_eq!(check_at(&unit, &v(1).app(constant(v(4))), 1024), Ok(()));
        assert_eq!(
            check_at(&unit, &v(1).app(constant(v(0))), 1024),
            Err(WrongClaim)
        );
    }

    #[test]
    fn removing_an_index_checks_the_original_receiver() {
        use super::{parse, replay::check_at, Term::Var as v};
        let source = r"Unary = #{ Zero; Next : Unary -> Unary; };
            choose = \ (_ : Unary) -> $ { 0 } = Unary;
            D = \ (i : Unary) -> $ { 0 } = #{ At : D (choose Unary.Zero).Zero; };
            D.At";
        let run = |t: &str| check_at(&parse(t.as_bytes()).unwrap(), &v(1).app(v(4)), 1024);
        assert_eq!(run(source), Ok(()));
        assert_eq!(
            run(&source.replace("choose Unary.Zero", "choose i")),
            Err(EscapingIndex)
        );
        // The family cannot supply constructors until its own declaration checks.
        let own = source.replace(
            "(choose Unary.Zero).Zero",
            r"((\ (T : $ { 0 }) -> $ { 0 } = T) (D i)).At",
        );
        assert_eq!(run(&own), Err(IllTyped));
    }

    #[test]
    fn copying_an_alias_has_a_separate_bound() {
        use super::{proof_tokens, Reader, COPY_LIMIT};
        let source = include_str!("qualified-constructors.sigmal");
        let mut names = Vec::new();
        let tokens = proof_tokens(source, &mut names).unwrap();
        let mut reader = Reader::new(&tokens, source.len());
        reader.copies = super::replay::Budget::new(1);
        let error = reader.unit().err().unwrap();
        assert_eq!(error.message, COPY_LIMIT);
        assert_eq!(&source[error.range], "Mark");
    }

    #[test]
    fn a_qualified_proof_keeps_the_requested_declarations() {
        use super::read;
        let source = SOURCE.replace("Same.Refl Unary Unary.Zero", "(Same Unary Unary.Zero).Refl");
        assert_eq!(
            check(source.as_bytes(), Zero, 1024),
            check(SOURCE.as_bytes(), Zero, 1024)
        );
        let wrong = source.replace("Unary.Zero).Refl", "Unary.Zero Unary.Zero).Refl");
        assert!(read(wrong.as_bytes()).is_err());
        assert_eq!(check(wrong.as_bytes(), Zero, 1024), Err(IllTyped));
    }

    #[test]
    fn an_earlier_value_can_fix_a_result_index() {
        use super::{parse, replay::check_at, Term::Var as v};

        // Here, At, z, Next, Zero, Unary.
        let unit = parse(include_bytes!("local-index.sigmal")).unwrap();
        assert_eq!(check_at(&unit, &v(1).app(v(4)), 1024), Ok(()));
        assert_eq!(
            check_at(&unit, &v(1).app(v(3).app(v(4))), 1024),
            Err(WrongClaim)
        );
    }

    #[test]
    fn normalization_cannot_supply_a_missing_index() {
        use super::{parse, replay::check_at, Term::Var as v};

        // Nearest first: At, Start, D, Next, Zero, Unary.
        let source = include_str!("computed-constructor.sigmal");
        let run = |s: &str| {
            check_at(
                &parse(s.as_bytes()).unwrap(),
                &v(2).app(v(4)).app(v(3).app(v(4))),
                1024,
            )
        };
        assert_eq!(run(source), Ok(()));
        assert_eq!(
            run(&source.replace("= k) Unary.Zero", "= k) i")),
            Err(EscapingIndex)
        );
        let annotation = source.replace(
            "-> Unary = k",
            r"-> (\ (_ : Unary) -> $ { 0 } = Unary) i = k",
        );
        assert_eq!(run(&annotation), Err(EscapingIndex));
        let swapped = source.replace(
            "D.At Unary.Zero (Unary.Next Unary.Zero)",
            "D.At (Unary.Next Unary.Zero) Unary.Zero",
        );
        assert_eq!(run(&swapped), Err(WrongClaim));
    }

    #[test]
    fn a_stored_type_raises_the_field_bound() {
        use super::{parse, replay::check_at, Term::Var as v};

        // Nearest first: Pack, Box, Next, Zero, Unary.
        let source = include_str!("packed-type.sigmal");
        let run = |s: &str| check_at(&parse(s.as_bytes()).unwrap(), &v(1).app(v(4)), 1024);
        assert_eq!(run(source), Ok(()));
        assert_eq!(run(&source.replace("$ { 1 }", "$ { 0 }")), Err(IllTyped));
        assert_eq!(
            run(&source.replace("Pack Unary Unary.Zero", "Pack ($ { 0 }) Unary")),
            Err(IllTyped)
        );
    }

    #[test]
    fn literal_levels_keep_their_exact_successors() {
        use super::{parse, replay::check_at};

        let run = |i: &str, j: &str| {
            let unit = parse(format!("$ {{ {i} }}").as_bytes()).unwrap();
            let claim = parse(format!("$ {{ {j} }}").as_bytes()).unwrap();
            check_at(&unit, &claim.body, 1024)
        };
        let wide = parse(include_bytes!("wide-universe.sigmal")).unwrap();
        let ty = parse(b"$ { 0x10000000000000000 }").unwrap().body;
        assert_eq!(check_at(&wide, &ty, 1024), Ok(()));
        assert_eq!(run("0xffffffffffffffff", "0"), Err(WrongClaim));
        assert_eq!(run("1", "3"), Err(WrongClaim));
        assert_eq!(run(&"9".repeat(639), "1e639"), Ok(()));
        assert!(parse(format!("$ {{ 0x{} }}", "f".repeat(502)).as_bytes()).is_ok());
        for level in [
            "1e640",
            "10e639",
            "1e99999999999999999999999999999999999999999",
        ] {
            let bad = SOURCE.replace("proof :", &format!("u : $ {{ {level} }} = Unary; proof :"));
            assert_eq!(check(bad.as_bytes(), Zero, 1024), Err(FixtureLimit));
        }
        let higher = SOURCE.replacen("$ { 0 }", "$ { 1 }", 1);
        assert_eq!(check(higher.as_bytes(), Zero, 1024), Err(Declarations));
    }

    #[test]
    fn constructor_callback_keeps_its_tag() {
        use super::{parse, replay::check_at, Term::Var as v};

        let source = include_str!("recursive-call.sigmal");
        let run = |s: &str, claim| check_at(&parse(s.as_bytes()).unwrap(), &claim, 1024);
        // Nearest first: Step, Tip, D, Next, Zero, Unary.
        let at_one = || v(2).app(v(3).app(v(4))).app(v(4));
        assert_eq!(run(source, at_one()), Ok(()));
        assert_eq!(
            run(source, v(2).app(v(4)).app(v(3).app(v(4)))),
            Err(WrongClaim)
        );
        let wrong_tag = source.replace("D.Tip (Unary.Next Unary.Zero)", "D.Tip Unary.Zero");
        assert_eq!(run(&wrong_tag, at_one()), Err(IllTyped));
        let escaped = source.replace("D tag k", "D tag i");
        assert_eq!(run(&escaped, at_one()), Err(EscapingIndex));
        let negative = source.replace(r"(\ (k : Unary) -> D tag k)", "(D tag Unary.Zero -> Unary)");
        assert_eq!(run(&negative, at_one()), Err(IllTyped));
    }

    #[test]
    fn a_call_with_two_zeros_still_checks_distinct_binders() {
        let (families, _) = SOURCE.split_once("identity =").unwrap();
        let program = format!(
            r"{families}
            first = \ (A : $ {{ 0 }}) (a : A) (b : A) -> A = a;
            keep = \ (n : Unary) (m : Unary) -> Same Unary (first Unary n m) n =
                Same.Refl Unary n;
            keep Unary.Zero Unary.Zero"
        );
        assert!(check(program.as_bytes(), Zero, 1024).is_ok());
        for bad in [
            program.replace("m) n =", "m) m ="),
            program.replace("Refl Unary n", "Refl Unary m"),
            program.replace("first Unary n m", "first Unary m n"),
        ] {
            assert_eq!(check(bad.as_bytes(), Zero, 1024), Err(IllTyped));
        }
    }

    #[test]
    fn check_unused_bindings_and_calls_under_binders() {
        let extra = |decl| {
            check(
                SOURCE
                    .replace("proof :", &format!("{decl} proof :"))
                    .as_bytes(),
                Zero,
                1024,
            )
        };
        for bad in [
            "bad : $ { 0 } = $ { 0 };",
            r"bad = \ (A : $ { 0 }) -> A = A A;",
            r"bad = \ (A : $ { 0 }) (x : A) -> Same A x x = Same.Refl A A;",
            "bad : Unary = identity Unary Same;",
        ] {
            assert_eq!(extra(bad), Err(IllTyped), "{bad}");
        }
        for good in [
            "Alias : $ { 0 } = Unary; z : Alias = Unary.Zero;",
            r"same = \ (A : $ { 0 }) (x : A) -> Same A (identity A x) x = Same.Refl A x;",
            r"compose = \ (f : Unary -> Unary) (x : Unary) -> Unary = f (f x);",
        ] {
            let outcome = extra(good);
            assert!(outcome.is_ok(), "{good} {outcome:?}");
        }
    }
}

#[cfg(all(test, c_reader_test))]
#[test]
fn c_host_reads_the_same_term_and_keeps_the_diagnostic_location() {
    extern "C" {
        fn check_identity_replay(
            input: *const u8,
            len: usize,
            bad: *const u8,
            bad_len: usize,
            pair: *const u8,
            pair_len: usize,
        ) -> i32;
        fn check_identity_reader(
            input: *const u8,
            len: usize,
            term: *const u8,
            term_len: usize,
        ) -> i32;
    }
    let input = include_bytes!("closed-identity.sigmal");
    let term = read(input).unwrap();
    let bad = include_str!("closed-identity.sigmal")
        .replace(") Unary.Zero =", ") (Unary.Next Unary.Zero) =");
    let pair = replay::check(input, replay::Endpoint::Zero, 1024).unwrap();
    assert_eq!(
        unsafe {
            check_identity_replay(
                input.as_ptr(),
                input.len(),
                bad.as_ptr(),
                bad.len(),
                pair.as_ptr(),
                pair.len(),
            )
        },
        0
    );
    assert_eq!(
        unsafe { check_identity_reader(input.as_ptr(), input.len(), term.as_ptr(), term.len()) },
        0
    );
}

#[cfg(test)]
#[test]
fn locations_in_decoded_input() {
    let decoded = [
        '\u{feff}', 'U', ' ', '=', ' ', '#', '{', ' ', 'Z', ';', ' ', '}', ';', '\r', '\n',
        '\u{2003}', 'U', '.', 'B', 'a', 'd',
    ];
    let text: String = decoded.into_iter().collect();
    let error = read(text.as_bytes()).unwrap_err();
    assert_eq!(error.range, 22..25);
    assert_eq!(&text[error.range], "Bad");
}

#[cfg(not(any(identity_reader_library, identity_reader_no_std)))]
fn main() -> Result<(), String> {
    use std::io::{self, Read};
    let mut input = Vec::new();
    io::stdin()
        .read_to_end(&mut input)
        .map_err(|e| e.to_string())?;
    let result = match std::env::args().nth(1).as_deref() {
        None => {
            let reading = read(&input)
                .map_err(|e| format!("bytes {}..{}: {}", e.range.start, e.range.end, e.message))?;
            println!("{reading}");
            return Ok(());
        }
        Some("--derive") => replay::declarations(&input),
        Some("--check-zero") => replay::check(&input, replay::Endpoint::Zero, 1024),
        Some("--check-one") => replay::check(&input, replay::Endpoint::Successor, 1024),
        _ => return Err("expected --derive, --check-zero or --check-one".into()),
    };
    match result {
        Ok(pair) => println!("{pair}"),
        Err(error) => {
            eprintln!("{error:?}");
            std::process::exit(error.status());
        }
    }
    Ok(())
}
