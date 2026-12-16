// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use alloc::{rc::Rc, string::String, vec::Vec};
use core::ops::Range;

#[derive(Debug, Clone)]
pub(crate) struct Expr {
    pub span: Range<usize>,
    pub kind: Form,
}

#[derive(Debug, Clone)]
pub(crate) enum Form {
    Var(String),
    Root(String),
    Number(String),
    Sort(Rc<Expr>),
    Apply(Rc<Expr>, Rc<Expr>),
    Project(Rc<Expr>, String),
    Lambda(Option<String>, Rc<Expr>, Rc<Expr>, Rc<Expr>),
    Pi(Option<String>, Rc<Expr>, Rc<Expr>),
    Block(Vec<Binding>, Option<Rc<Expr>>),
    Record(Vec<(String, Expr)>),
    Row(Vec<(String, Expr)>),
    Enum(Vec<(String, Expr)>),
    ImplicitResult,
    Match(Rc<Expr>, Option<Rc<Expr>>, Vec<Arm>),
}

#[derive(Debug, Clone)]
pub(crate) struct Arm {
    pub key: String,
    pub binders: Vec<Option<String>>,
    pub body: Expr,
}

#[derive(Debug, Clone)]
pub(crate) enum Binding {
    Define(Option<String>, Option<Expr>, Expr),
    Open(Option<Vec<(String, Option<String>)>>, Expr),
    Destructure(String, Vec<Option<String>>, Expr),
}
