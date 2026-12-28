// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use crate::syntax::{Arm, Binding, Expr, Form, Identity, Key, Target};
use alloc::vec::Vec;
use core::ops::Range;

enum Entry<'a> {
    Name(&'a str, &'a Range<usize>, Option<&'a Expr>),
    Any,
}

struct Navigator<'a> {
    byte: usize,
    scope: Vec<Entry<'a>>,
    answer: Option<Range<usize>>,
}

pub(super) fn definition_at(expr: &Expr, byte: usize) -> Option<Range<usize>> {
    let mut navigator = Navigator {
        byte,
        scope: Vec::new(),
        answer: None,
    };
    navigator.expr(expr);
    navigator.answer
}

impl<'a> Navigator<'a> {
    fn lookup(&self, name: &str) -> Option<(&'a Range<usize>, Option<&'a Expr>)> {
        for entry in self.scope.iter().rev() {
            match entry {
                Entry::Name(found, span, value) if *found == name => return Some((span, *value)),
                Entry::Any => return None,
                _ => {}
            }
        }
        None
    }

    fn identity(&mut self, identity: &'a Identity) {
        if let Identity::Computed(expr) = identity {
            self.expr(expr);
        }
    }

    fn key(&mut self, key: &'a Key) {
        self.identity(&key.name);
    }

    fn bind(&mut self, key: &'a Key) {
        match &key.name {
            Identity::Text(name) => self.scope.push(Entry::Name(name, &key.span, None)),
            Identity::Computed(_) => self.scope.push(Entry::Any),
            Identity::Local(_) => (),
        }
    }

    fn bind_value(&mut self, key: &'a Key, value: &'a Expr) {
        if let Identity::Text(name) = &key.name {
            let record = self.record_of(value);
            self.scope.push(Entry::Name(name, &key.span, record));
        } else {
            self.bind(key);
        }
    }

    fn record_of(&self, value: &'a Expr) -> Option<&'a Expr> {
        match &unwrapped(value).kind {
            Form::Record(_) => Some(value),
            Form::Block(_, Some(tail)) if matches!(unwrapped(tail).kind, Form::Record(_)) => {
                Some(tail)
            }
            Form::Var(base) => match &base.name {
                Identity::Text(base) => self.lookup(base).and_then(|(_, value)| value),
                _ => None,
            },
            _ => None,
        }
    }

    fn reference(&mut self, key: &'a Key) {
        self.key(key);
        if key.span.contains(&self.byte)
            && let Identity::Text(name) = &key.name
        {
            self.answer = self.lookup(name).map(|(span, _)| span.clone());
        }
    }

    fn inductive(&mut self, value: &'a Expr, name: &'a Key) -> bool {
        let Identity::Text(text) = &name.name else {
            return false;
        };
        let mut family = value;
        while let Form::Ascribe(inner, _) = &family.kind {
            family = inner;
        }
        let (parameters, result, body) = match &family.kind {
            Form::Enum(..) => (None, None, family),
            Form::Lambda(parameters, result, body) if matches!(body.kind, Form::Enum(..)) => (
                Some(parameters.as_slice()),
                Some(result.as_ref()),
                body.as_ref(),
            ),
            _ => return false,
        };
        let base = self.scope.len();
        let mut outer = value;
        while let Form::Ascribe(inner, annotation) = &outer.kind {
            self.expr(annotation);
            outer = inner;
        }
        if let Some(parameters) = parameters {
            for (parameter, domain) in parameters {
                self.expr(domain);
                if let Some(parameter) = parameter {
                    self.key(parameter);
                    self.bind(parameter);
                }
            }
        }
        if let Some(result) = result {
            self.expr(result);
        }
        let Form::Enum(identity, constructors) = &body.kind else {
            unreachable!()
        };
        if let Some(identity) = identity {
            self.identity(identity);
        }
        for (key, _) in constructors {
            self.key(key);
        }
        let shadowed = self.scope[base..].iter().any(|entry| match entry {
            Entry::Name(other, _, _) => *other == text,
            Entry::Any => true,
        });
        if !shadowed {
            self.bind(name);
        }
        for (_, signature) in constructors {
            self.expr(signature);
        }
        self.scope.truncate(base);
        true
    }

    fn recursive(&mut self, value: &'a Expr, name: &'a Key) -> bool {
        let Identity::Text(_) = &name.name else {
            return false;
        };
        let mut tail = value;
        let mut has_lambda = false;
        loop {
            tail = match &tail.kind {
                Form::Ascribe(inner, _) => inner,
                Form::Lambda(_, _, body) => {
                    has_lambda = true;
                    body
                }
                _ => break,
            };
        }
        if !has_lambda || !matches!(tail.kind, Form::Match(..)) {
            return false;
        }
        let base = self.scope.len();
        let mut outer = value;
        loop {
            match &outer.kind {
                Form::Ascribe(inner, annotation) => {
                    self.expr(annotation);
                    outer = inner;
                }
                Form::Lambda(parameters, result, body) => {
                    for (parameter, domain) in parameters {
                        self.expr(domain);
                        if let Some(parameter) = parameter {
                            self.key(parameter);
                            self.bind(parameter);
                        }
                    }
                    self.expr(result);
                    outer = body;
                }
                _ => break,
            }
        }
        let Form::Match(subject, motive, arms) = &outer.kind else {
            unreachable!()
        };
        self.expr(subject);
        if let Some(motive) = motive {
            self.expr(motive);
        }
        for arm in arms {
            self.arm(arm, Some((name, base)));
        }
        self.scope.truncate(base);
        true
    }

    fn arm(&mut self, arm: &'a Arm, recursive: Option<(&'a Key, usize)>) {
        let base = self.scope.len();
        self.key(&arm.key);
        for binder in &arm.binders {
            if let Some(name) = &binder.name {
                self.key(name);
            }
        }
        if let Some((key, start)) = recursive
            && let Identity::Text(text) = &key.name
            && !self.scope[start..].iter().any(|entry| match entry {
                Entry::Name(other, _, _) => *other == text,
                Entry::Any => true,
            })
        {
            self.bind(key);
        }
        for binder in &arm.binders {
            if let Some(annotation) = &binder.annotation {
                self.expr(annotation);
            }
            if let Some(name) = &binder.name {
                self.bind(name);
            }
        }
        self.expr(&arm.body);
        self.scope.truncate(base);
    }

    fn binding(&mut self, binding: &'a Binding) {
        match binding {
            Binding::Define(name, annotation, value) => {
                if let Some(name) = name {
                    self.key(name);
                }
                if let Some(annotation) = annotation {
                    self.expr(annotation);
                }
                if let Some(name) = name
                    && self.inductive(value, name)
                {
                    self.bind(name);
                    return;
                }
                if let Some(name) = name
                    && self.recursive(value, name)
                {
                    self.bind(name);
                    return;
                }
                let base = self.scope.len();
                if name
                    .as_ref()
                    .is_some_and(|key| matches!(key.name, Identity::Computed(_)))
                {
                    self.scope.push(Entry::Any);
                }
                self.expr(value);
                self.scope.truncate(base);
                if let Some(name) = name {
                    self.bind_value(name, value);
                }
            }
            Binding::Register(_, ty, value) => {
                self.expr(ty);
                self.expr(value);
            }
            Binding::Open(keys, value) => {
                self.expr(value);
                let Some(keys) = keys else {
                    self.scope.push(Entry::Any);
                    return;
                };
                // The checker resolves every selector and target before opening fields.
                for (key, target, _) in keys {
                    self.key(key);
                    if let Target::Named(name) = target {
                        self.key(name);
                    }
                }
                for (key, target, annotation) in keys {
                    if let Some(annotation) = annotation {
                        self.expr(annotation);
                    }
                    match target {
                        Target::Same => self.bind(key),
                        Target::Named(name) => self.bind(name),
                        Target::Discard => (),
                    }
                }
            }
            Binding::Destructure(key, binders, value) => {
                self.expr(value);
                self.key(key);
                for binder in binders {
                    if let Some(name) = &binder.name {
                        self.key(name);
                    }
                }
                for binder in binders {
                    if let Some(annotation) = &binder.annotation {
                        self.expr(annotation);
                    }
                    if let Some(name) = &binder.name {
                        self.bind(name);
                    }
                }
            }
        }
    }

    fn expr(&mut self, expr: &'a Expr) {
        match &expr.kind {
            Form::Var(key) => self.reference(key),
            Form::Root(key) => self.key(key),
            Form::Sort(level) => self.expr(level),
            Form::Apply(function, argument) | Form::Ascribe(function, argument) => {
                self.expr(function);
                self.expr(argument);
            }
            Form::Project(value, key) => {
                self.expr(value);
                self.key(key);
                if key.span.contains(&self.byte)
                    && let Identity::Text(name) = &key.name
                {
                    let receiver = self.record_of(value);
                    self.answer = receiver.and_then(|value| record_field(value, name));
                }
            }
            Form::Pi(name, domain, result) => {
                self.expr(domain);
                let base = self.scope.len();
                if let Some(name) = name {
                    self.key(name);
                    self.bind(name);
                }
                self.expr(result);
                self.scope.truncate(base);
            }
            Form::Lambda(parameters, result, body) => {
                let base = self.scope.len();
                for (name, domain) in parameters {
                    self.expr(domain);
                    if let Some(name) = name {
                        self.key(name);
                        self.bind(name);
                    }
                }
                self.expr(result);
                self.expr(body);
                self.scope.truncate(base);
            }
            Form::Decrease(name, proof, body) => {
                self.expr(proof);
                let base = self.scope.len();
                self.key(name);
                self.bind(name);
                self.expr(body);
                self.scope.truncate(base);
            }
            Form::Block(bindings, tail) => {
                let base = self.scope.len();
                for binding in bindings {
                    self.binding(binding);
                }
                if let Some(tail) = tail {
                    self.expr(tail);
                }
                self.scope.truncate(base);
            }
            Form::Record(fields) | Form::Row(_, fields) => {
                let base = self.scope.len();
                if let Form::Row(Some(identity), _) = &expr.kind {
                    self.identity(identity);
                }
                for (key, value) in fields {
                    self.key(key);
                    self.expr(value);
                    if matches!(&expr.kind, Form::Record(_)) {
                        self.bind_value(key, value);
                    } else {
                        self.bind(key);
                    }
                }
                self.scope.truncate(base);
            }
            Form::Enum(identity, constructors) => {
                if let Some(identity) = identity {
                    self.identity(identity);
                }
                for (key, ty) in constructors {
                    self.key(key);
                    self.expr(ty);
                }
            }
            Form::Match(value, motive, arms) => {
                self.expr(value);
                if let Some(motive) = motive {
                    self.expr(motive);
                }
                for arm in arms {
                    self.arm(arm, None);
                }
            }
            Form::Literal(_)
            | Form::Local(_)
            | Form::Hole
            | Form::Number(_)
            | Form::ImplicitResult => (),
        }
    }
}

fn unwrapped(mut value: &Expr) -> &Expr {
    while let Form::Ascribe(inner, _) = &value.kind {
        value = inner;
    }
    value
}

fn record_field(value: &Expr, name: &str) -> Option<Range<usize>> {
    let Form::Record(fields) = &unwrapped(value).kind else {
        return None;
    };
    let mut found = None;
    for (key, _) in fields {
        let Identity::Text(text) = &key.name else {
            return None;
        };
        if text == name {
            if found.is_some() {
                return None;
            }
            found = Some(key.span.clone());
        }
    }
    found
}
