// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use crate::kernel::Symbol;
use alloc::{rc::Rc, string::String, vec::Vec};
use core::{cell::OnceCell, ops::Range};

#[derive(Debug, Clone)]
pub(crate) enum Origin {
    Profile,
    Entry,
    Unit(Rc<str>),
}

// Each parse belongs to one append-only arena. An introduction binds one
// slot, even in a shared annotation or a rechecked signature. No slot leaves the request.
#[derive(Debug, Clone)]
pub(crate) struct Site {
    pub slot: Rc<OnceCell<usize>>,
    pub origin: Origin,
    pub offset: usize,
    pub path: Rc<OnceCell<Vec<SitePart>>>,
}

#[derive(Debug, Clone)]
pub(crate) enum SitePart {
    Role(u8),
    Index(usize),
    Key(Rc<OnceCell<Symbol>>),
}

#[derive(Debug, Clone)]
pub(crate) enum Identity {
    Local(Site),
    Text(String),
    Computed(Rc<Expr>),
}

#[derive(Debug, Clone)]
pub(crate) struct Expr {
    pub span: Range<usize>,
    pub kind: Form,
}

#[derive(Debug, Clone)]
pub(crate) struct Key {
    pub name: Identity,
    pub span: Range<usize>,
    pub resolved: Rc<OnceCell<Symbol>>,
}

#[derive(Debug, Clone, Eq, PartialEq)]
pub(crate) enum Literal {
    Text(String),
    Bytes(Vec<u8>),
    CString(Vec<u8>),
}

#[derive(Debug, Clone)]
pub(crate) enum Form {
    Literal(Literal),
    Local(Site),
    Var(Key),
    Hole,
    Root(Key),
    Number(String),
    Sort(Rc<Expr>),
    Apply(Rc<Expr>, Rc<Expr>),
    Ascribe(Rc<Expr>, Rc<Expr>),
    Project(Rc<Expr>, Key),
    // One written group shares a result annotation. The checker builds
    // the nested products and lambdas after checking its parameters.
    Lambda(Vec<(Option<Key>, Expr)>, Rc<Expr>, Rc<Expr>),
    // Only the final lambda of a definition can carry this body.
    Decrease(Key, Rc<Expr>, Rc<Expr>),
    Pi(Option<Key>, Rc<Expr>, Rc<Expr>),
    Block(Vec<Binding>, Option<Rc<Expr>>),
    Record(Vec<(Key, Expr)>),
    Row(Option<Identity>, Vec<(Key, Expr)>),
    Enum(Option<Identity>, Vec<(Key, Expr)>),
    ImplicitResult,
    Match(Rc<Expr>, Option<Rc<Expr>>, Vec<Arm>),
}

#[derive(Debug, Clone)]
pub(crate) struct Arm {
    pub key: Key,
    pub binders: Vec<PatternBinder>,
    pub body: Expr,
}

#[derive(Debug, Clone)]
pub(crate) struct PatternBinder {
    pub name: Option<Key>,
    pub annotation: Option<Expr>,
}

#[derive(Debug, Clone)]
pub(crate) enum Target {
    Same,
    Named(Key),
    Discard,
}

#[derive(Debug, Clone)]
pub(crate) enum Binding {
    Define(Option<Key>, Option<Expr>, Expr),
    Register(Range<usize>, Expr, Expr),
    Open(Option<Vec<(Key, Target, Option<Expr>)>>, Expr),
    Destructure(Key, Vec<PatternBinder>, Expr),
}
