// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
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
    Var(String),
    Hole,
    Root(Key),
    Number(String),
    Sort(Rc<Expr>),
    Apply(Rc<Expr>, Rc<Expr>),
    Project(Rc<Expr>, Key),
    // One written group shares a result annotation. The checker builds
    // the nested products and lambdas after checking its parameters.
    Lambda(Vec<(Option<String>, Expr)>, Rc<Expr>, Rc<Expr>),
    // Only the final lambda of a definition can carry this body.
    Decrease(String, Rc<Expr>, Rc<Expr>),
    Pi(Option<String>, Rc<Expr>, Rc<Expr>),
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
    pub binders: Vec<Option<String>>,
    pub body: Expr,
}

#[derive(Debug, Clone)]
pub(crate) enum Target {
    Same,
    Named(String, Range<usize>),
    Discard,
}

#[derive(Debug, Clone)]
pub(crate) enum Binding {
    Define(Option<String>, Option<Expr>, Expr),
    Register(Range<usize>, Expr, Expr),
    Open(Option<Vec<(Key, Target)>>, Expr),
    Destructure(Key, Vec<Option<String>>, Expr),
}
