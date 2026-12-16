// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use alloc::{rc::Rc, string::String, vec::Vec};
use core::{cell::OnceCell, ops::Range};

// Each parse belongs to one append-only arena. An introduction binds one
// slot, even in a shared annotation or a rechecked signature. No slot leaves the request.
pub(crate) type Site = Rc<OnceCell<usize>>;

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
    pub text: String,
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
    Root(Key),
    Number(String),
    Sort(Rc<Expr>),
    Apply(Rc<Expr>, Rc<Expr>),
    Project(Rc<Expr>, Key),
    Lambda(Option<String>, Rc<Expr>, Rc<Expr>, Rc<Expr>),
    Pi(Option<String>, Rc<Expr>, Rc<Expr>),
    Block(Vec<Binding>, Option<Rc<Expr>>),
    Record(Vec<(String, Expr)>),
    Row(Option<Identity>, Vec<(String, Expr)>),
    Enum(Option<Identity>, Vec<(String, Expr)>),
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
pub(crate) enum Binding {
    Define(Option<String>, Option<Expr>, Expr),
    Open(Option<Vec<(Key, Option<Key>)>>, Expr),
    Destructure(Key, Vec<Option<String>>, Expr),
}
