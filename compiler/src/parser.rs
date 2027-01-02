// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use alloc::{rc::Rc, string::String, vec::Vec};
use core::{cell::OnceCell, ops::Range};

use crate::{
    Diagnostic,
    lexer::{Kind, Token, lex},
    syntax::{
        Arm, Binding, Expr, Form, Identity, Key, Literal, Origin, PatternBinder, Site, Target,
    },
};

const MAX_DEPTH: usize = 64;
const MAX_PARAMETERS: usize = 64;
type TextRoots = Vec<(String, Range<usize>)>;

pub(crate) fn parse(source: &str) -> Result<Expr, Diagnostic> {
    parse_unit(source, Origin::Profile)
}

pub(crate) fn parse_unit(source: &str, origin: Origin) -> Result<Expr, Diagnostic> {
    parse_with_roots(source, origin, false).map(|(expr, _)| expr)
}

pub(crate) fn parse_unit_tokens(tokens: Vec<Token>, origin: Origin) -> Result<Expr, Diagnostic> {
    parse_tokens(tokens, origin, false).map(|(expr, _)| expr)
}

pub(crate) fn text_roots(source: &str) -> Result<TextRoots, Diagnostic> {
    parse_with_roots(source, Origin::Profile, true).map(|(_, roots)| roots.unwrap_or_default())
}

fn parse_with_roots(
    source: &str,
    origin: Origin,
    collect_roots: bool,
) -> Result<(Expr, Option<TextRoots>), Diagnostic> {
    parse_tokens(lex(source)?, origin, collect_roots)
}

fn parse_tokens(
    tokens: Vec<Token>,
    origin: Origin,
    collect_roots: bool,
) -> Result<(Expr, Option<TextRoots>), Diagnostic> {
    let closers = matching_delimiters(&tokens)?;
    let mut parser = Parser {
        origin,
        tokens,
        closers,
        next: 0,
        nesting: 0,
        roots: collect_roots.then(Vec::new),
    };
    let start = parser.token().span.start;
    let expr = parser.body(start, End::Input)?.expr;
    crate::check::sites::assign(&expr)?;
    // DECISION(2026-12-24): Assign sites in a uniform unit block before removing an empty wrapper. Why: adding the first binding must preserve local paths without adding checker depth.
    let expr = match expr {
        Expr {
            kind: Form::Block(bindings, Some(result)),
            ..
        } if bindings.is_empty() => Rc::try_unwrap(result).unwrap_or_else(|rc| (*rc).clone()),
        expr => expr,
    };
    Ok((expr, parser.roots))
}

fn matching_delimiters(tokens: &[Token]) -> Result<Vec<usize>, Diagnostic> {
    let mut closers = Vec::new();
    closers
        .try_reserve_exact(tokens.len())
        .map_err(|_| Diagnostic::limit("cannot allocate delimiter table"))?;
    closers.resize(tokens.len(), 0);
    let mut stack = Vec::new();
    for (index, token) in tokens.iter().enumerate() {
        let Kind::Punct(text) = &token.kind else {
            continue;
        };
        match text.as_str() {
            "(" | "{" => {
                if stack.len() == MAX_DEPTH {
                    return Err(depth_error(token.span.clone()));
                }
                stack.push(index);
            }
            ")" | "}" => {
                let expected = if text == ")" { "(" } else { "{" };
                let Some(open) = stack
                    .pop()
                    .filter(|&open| is_punct(&tokens[open], expected))
                else {
                    return Err(Diagnostic::new(
                        token.span.clone(),
                        "unexpected closing delimiter",
                    ));
                };
                closers[open] = index;
            }
            _ => {}
        }
    }
    if let Some(open) = stack.pop() {
        return Err(Diagnostic::new(
            tokens[open].span.clone(),
            "unclosed delimiter",
        ));
    }
    Ok(closers)
}

fn depth_error(span: Range<usize>) -> Diagnostic {
    Diagnostic {
        span,
        ..Diagnostic::limit("expression nesting limit exceeded")
    }
}

struct Parsed {
    expr: Expr,
    depth: usize,
}

impl Parsed {
    fn new(span: Range<usize>, kind: Form, children_depth: usize) -> Result<Self, Diagnostic> {
        if children_depth >= MAX_DEPTH {
            return Err(depth_error(span));
        }
        Ok(Self {
            expr: Expr { span, kind },
            depth: children_depth + 1,
        })
    }

    fn share(self) -> Rc<Expr> {
        Rc::new(self.expr)
    }
}

#[derive(Clone, Copy)]
struct Context {
    lambda_body: bool,
    match_header: bool,
    ascription: bool,
}

impl Context {
    const EXPRESSION: Self = Self {
        lambda_body: true,
        match_header: false,
        ascription: true,
    };
    const MATCH_HEADER: Self = Self {
        match_header: true,
        ..Self::EXPRESSION
    };

    fn annotation(self) -> Self {
        Self {
            lambda_body: false,
            ascription: false,
            ..self
        }
    }

    fn without_ascription(self) -> Self {
        Self {
            ascription: false,
            ..self
        }
    }
}

#[derive(Clone, Copy)]
enum End {
    Input,
    Brace,
}

struct Parameter {
    start: usize,
    name: Option<Key>,
    domain: Parsed,
}

struct Parser {
    origin: Origin,
    tokens: Vec<Token>,
    closers: Vec<usize>,
    next: usize,
    nesting: usize,
    roots: Option<TextRoots>,
}

impl Parser {
    fn token(&self) -> &Token {
        &self.tokens[self.next]
    }

    fn punct_at(&self, index: usize, text: &str) -> bool {
        self.tokens
            .get(index)
            .is_some_and(|token| is_punct(token, text))
    }

    fn at(&self, text: &str) -> bool {
        self.punct_at(self.next, text)
    }

    fn binder_end(&self, index: usize) -> Option<usize> {
        let inside = index + 1;
        let name_end = if self.punct_at(inside, "@") && self.punct_at(inside + 1, "{") {
            self.closers[inside + 1] + 1
        } else {
            inside + 1
        };
        if self.punct_at(index, "(")
            && (self.punct_at(inside, "_") || self.tokens.get(inside).is_some_and(is_name))
            && self.punct_at(name_end, ":")
        {
            Some(self.closers[index] + 1)
        } else if self.punct_at(index, "@") && self.punct_at(index + 1, "{") {
            Some(self.closers[index + 1] + 1)
        } else if self.punct_at(index, "_") || self.tokens.get(index).is_some_and(is_name) {
            Some(index + 1)
        } else {
            None
        }
    }

    fn eat(&mut self, text: &str) -> bool {
        if !self.at(text) {
            return false;
        }
        self.next += 1;
        true
    }

    fn require(&mut self, text: &str, message: &str) -> Result<(), Diagnostic> {
        if self.eat(text) {
            return Ok(());
        }
        Err(self.error(message))
    }

    fn error(&self, message: &str) -> Diagnostic {
        Diagnostic::new(self.token().span.clone(), message)
    }

    fn take_text(&mut self) -> String {
        let (Kind::Name(text) | Kind::Punct(text)) = &mut self.tokens[self.next].kind else {
            unreachable!()
        };
        let text = core::mem::take(text);
        self.next += 1;
        text
    }

    fn previous_end(&self) -> usize {
        self.tokens[self.next - 1].span.end
    }

    fn lookup_key(&mut self) -> Result<(Key, usize), Diagnostic> {
        let start = self.token().span.start;
        let (name, depth) = if self.brace_form("@") {
            self.next += 2;
            let expr = self.expression(Context::EXPRESSION)?;
            self.require("}", "expected '}' after key expression")?;
            let depth = expr.depth;
            (Identity::Computed(expr.share()), depth)
        } else if self.at("_") || is_name(self.token()) {
            (Identity::Text(self.take_text()), 0)
        } else {
            return Err(self.error("expected a field or constructor key"));
        };
        Ok((
            Key {
                name,
                span: start..self.previous_end(),
                resolved: Rc::new(OnceCell::new()),
            },
            depth,
        ))
    }

    fn binder_name(&mut self, depth: &mut usize) -> Result<Option<Key>, Diagnostic> {
        if self.eat("_") {
            return Ok(None);
        }
        if !is_name(self.token()) {
            return Err(self.error("expected a binding name or '_'"));
        }
        let (key, child) = self.lookup_key()?;
        *depth = (*depth).max(child);
        Ok(Some(key))
    }

    fn brace_form(&self, sigil: &str) -> bool {
        self.at(sigil) && self.punct_at(self.next + 1, "{")
    }

    fn at_end(&self, end: End) -> bool {
        match end {
            End::Input => self.token().kind == Kind::Eof,
            End::Brace => self.at("}"),
        }
    }

    fn item_has_semicolon(&self) -> bool {
        let mut index = self.next + 1;
        while let Some(token) = self.tokens.get(index) {
            if is_punct(token, ";") {
                return true;
            }
            if is_punct(token, "}") || token.kind == Kind::Eof {
                return false;
            }
            if is_punct(token, "(") || is_punct(token, "{") {
                index = self.closers[index] + 1;
            } else {
                index += 1;
            }
        }
        false
    }

    fn body(&mut self, start: usize, end: End) -> Result<Parsed, Diagnostic> {
        let mut bindings = Vec::new();
        let mut depth = 0;
        let mut result = None;
        while !self.at_end(end) {
            let binding_start = self.token().span.start;
            let after_key = if self.brace_form("@") {
                self.closers[self.next + 1] + 1
            } else {
                self.next + 1
            };
            let mut after_binders = after_key;
            while let Some(end) = self.binder_end(after_binders) {
                after_binders = end;
            }
            let (binding, binding_depth) =
                if self.brace_form("&") && self.punct_at(self.closers[self.next + 1] + 1, "=") {
                    self.open_binding()?
                } else if self.at("_")
                    && (self.punct_at(self.next + 1, ":") || self.punct_at(self.next + 1, "="))
                    || is_name(self.token())
                        && (self.punct_at(after_key, ":") || self.punct_at(after_key, "="))
                {
                    self.definition()?
                } else if self.at("_") && self.item_has_semicolon() {
                    self.registration()?
                } else if (is_name(self.token()) || self.brace_form("@"))
                    && after_binders > after_key
                    && self.punct_at(after_binders, "=")
                {
                    self.constructor_binding()?
                } else {
                    let expression = self.expression(Context::EXPRESSION)?;
                    depth = depth.max(expression.depth);
                    result = Some(expression);
                    break;
                };
            depth = depth.max(binding_depth);
            bindings.try_reserve(1).map_err(|_| {
                Diagnostic::limit("cannot allocate block bindings")
                    .at(&(binding_start..self.previous_end()))
            })?;
            bindings.push(binding);
        }
        if !self.at_end(end) {
            return Err(self.error(match end {
                End::Brace => "expected '}' after block result",
                End::Input => "expected end of input after compile-unit result",
            }));
        }
        let finish = self.token().span.end;
        if matches!(end, End::Brace) {
            self.next += 1;
        }
        Parsed::new(
            start..finish,
            Form::Block(bindings, result.map(Parsed::share)),
            depth,
        )
    }

    fn definition(&mut self) -> Result<(Binding, usize), Diagnostic> {
        let mut depth = 0;
        let name = self.binder_name(&mut depth)?;
        let annotation = if self.eat(":") {
            Some(self.expression(Context::EXPRESSION.annotation())?)
        } else {
            None
        };
        self.require("=", "expected '=' in definition")?;
        let value = self.expression(Context::EXPRESSION)?;
        self.require(";", "expected ';' after definition")?;
        let depth = annotation
            .as_ref()
            .map_or(depth, |expr| depth.max(expr.depth))
            .max(value.depth);
        Ok((
            Binding::Define(name, annotation.map(|expr| Rc::new(expr.expr)), value.expr),
            depth,
        ))
    }

    fn registration(&mut self) -> Result<(Binding, usize), Diagnostic> {
        let span = self.token().span.clone();
        self.next += 1;
        let ty = self.expression(Context::EXPRESSION.annotation())?;
        self.require("=", "expected '=' in default registration")?;
        let value = self.expression(Context::EXPRESSION)?;
        self.require(";", "expected ';' after default")?;
        Ok((
            Binding::Register(span, Rc::new(ty.expr), value.expr),
            ty.depth.max(value.depth),
        ))
    }

    fn open_binding(&mut self) -> Result<(Binding, usize), Diagnostic> {
        self.next += 2;
        let mut depth = 0;
        let selectors = if self.eat("...") {
            None
        } else {
            let mut selectors = Vec::new();
            loop {
                let discard = self.at("_");
                let (key, key_depth) = self.lookup_key()?;
                depth = depth.max(key_depth);
                let target = if self.eat("=") {
                    self.binder_name(&mut depth)?
                        .map_or(Target::Discard, Target::Named)
                } else if discard {
                    return Err(self.error("expected a local name for the '_' field"));
                } else {
                    Target::Same
                };
                let annotation = if self.eat(":") {
                    let ty = self.expression(Context::EXPRESSION.without_ascription())?;
                    depth = depth.max(ty.depth);
                    Some(ty.expr)
                } else {
                    None
                };
                selectors.push((key, target, annotation));
                if !self.eat(";") || self.at("}") {
                    break;
                }
            }
            Some(selectors)
        };
        self.require("}", "expected '}' after record selection")?;
        self.require("=", "expected '=' after record selection")?;
        let value = self.expression(Context::EXPRESSION)?;
        self.require(";", "expected ';' after record binding")?;
        Ok((Binding::Open(selectors, value.expr), value.depth.max(depth)))
    }

    fn constructor_binding(&mut self) -> Result<(Binding, usize), Diagnostic> {
        let (key, mut depth) = self.lookup_key()?;
        let binders = self.pattern_binders(&mut depth)?;
        self.require("=", "expected '=' after constructor binding pattern")?;
        let value = self.expression(Context::EXPRESSION)?;
        self.require(";", "expected ';' after constructor binding")?;
        Ok((
            Binding::Destructure(key, binders, value.expr),
            value.depth.max(depth),
        ))
    }

    fn expression(&mut self, context: Context) -> Result<Parsed, Diagnostic> {
        if self.nesting == MAX_DEPTH {
            return Err(depth_error(self.token().span.clone()));
        }
        self.nesting += 1;
        let result = self.expression_inner(context);
        self.nesting -= 1;
        result
    }

    fn expression_inner(&mut self, context: Context) -> Result<Parsed, Diagnostic> {
        let mut left = if self.at("\\") {
            let function = self.abstraction(context)?;
            if matches!(function.expr.kind, Form::Lambda(..)) {
                return Ok(function);
            }
            function
        } else {
            self.operand(context)?
        };
        while self.starts_argument(context) {
            left = Self::apply(left, self.operand(context)?)?;
        }
        if self.at("\\") {
            let argument = self.abstraction(context)?;
            let has_body = matches!(argument.expr.kind, Form::Lambda(..));
            left = Self::apply(left, argument)?;
            if has_body {
                return Ok(left);
            }
        }
        if self.eat("->") {
            let right = self.expression(context.without_ascription())?;
            let span = left.expr.span.start..right.expr.span.end;
            let depth = left.depth.max(right.depth);
            left = Parsed::new(span, Form::Pi(None, left.share(), right.share()), depth)?;
        }
        if context.ascription && !context.match_header && self.eat(":") {
            let ty = self.expression(context.without_ascription())?;
            let span = left.expr.span.start..ty.expr.span.end;
            let depth = left.depth.max(ty.depth);
            left = Parsed::new(span, Form::Ascribe(left.share(), ty.share()), depth)?;
        }
        Ok(left)
    }

    fn starts_argument(&self, context: Context) -> bool {
        match &self.token().kind {
            Kind::Name(_) | Kind::Number(_) | Kind::Literal(_) => true,
            Kind::Punct(text) => match text.as_str() {
                "{" => !context.match_header,
                "(" | "&" | "$" | "#" | "@" | "^" | "&@" | "#@" | "_" => true,
                _ => false,
            },
            Kind::Eof => false,
        }
    }

    fn apply(function: Parsed, argument: Parsed) -> Result<Parsed, Diagnostic> {
        let span = function.expr.span.start..argument.expr.span.end;
        let depth = function.depth.max(argument.depth);
        Parsed::new(span, Form::Apply(function.share(), argument.share()), depth)
    }

    fn parameters(&mut self) -> Result<Vec<Parameter>, Diagnostic> {
        let mut parameters = Vec::new();
        while self.at("(") {
            let start = self.token().span.start;
            self.next += 1;
            let mut depth = 0;
            let name = self.binder_name(&mut depth)?;
            self.require(":", "expected ':' in parameter")?;
            let mut domain = self.expression(Context::EXPRESSION.without_ascription())?;
            domain.depth = domain.depth.max(depth);
            self.require(")", "expected ')' after parameter type")?;
            if parameters.len() == MAX_PARAMETERS {
                return Err(depth_error(start..self.previous_end()));
            }
            parameters.push(Parameter {
                start,
                name,
                domain,
            });
        }
        Ok(parameters)
    }

    fn abstraction(&mut self, context: Context) -> Result<Parsed, Diagnostic> {
        let start = self.token().span.start;
        self.next += 1;
        let mut parameters = self.parameters()?;
        if parameters.is_empty() {
            return Err(self.error("expected a typed parameter after '\\'"));
        }
        let clause = if self.eat("^") {
            let start = self.tokens[self.next - 1].span.start;
            if parameters.last().is_none_or(|p| p.name.is_none()) {
                return Err(self.error("a decrease clause needs a named final parameter"));
            }
            self.require("(", "expected '(' in decrease clause")?;
            let mut depth = 0;
            let Some(name) = self.binder_name(&mut depth)? else {
                return Err(self.error("expected a name for the recursive callback"));
            };
            self.require("=", "expected '=' in decrease clause")?;
            let mut proof = self.expression(Context::EXPRESSION)?;
            proof.depth = proof.depth.max(depth);
            self.require(")", "expected ')' after accessibility proof")?;
            Some((start, name, proof))
        } else {
            None
        };
        self.require("->", "expected '->' after parameters")?;
        let mut result = self.expression(context.annotation())?;
        let mut body = if context.lambda_body && self.eat("=") {
            Some(self.expression(context)?)
        } else {
            None
        };
        if let Some((start, name, proof)) = clause {
            let Some(inner) = body else {
                return Err(self.error("a decrease clause requires a function body"));
            };
            let span = start..inner.expr.span.end;
            let depth = proof.depth.max(inner.depth);
            body = Some(Parsed::new(
                span,
                Form::Decrease(name, proof.share(), inner.share()),
                depth,
            )?);
        }
        if let Some(inner) = body {
            let mut depth = result.depth.max(inner.depth);
            let params = parameters
                .into_iter()
                .map(|p| {
                    depth = depth.max(p.domain.depth);
                    (p.name, p.domain.expr)
                })
                .collect();
            return Parsed::new(
                start..inner.expr.span.end,
                Form::Lambda(params, result.share(), inner.share()),
                depth,
            );
        }
        while let Some(Parameter {
            start: parameter_start,
            name,
            domain,
        }) = parameters.pop()
        {
            let binder_start = if parameters.is_empty() {
                start
            } else {
                parameter_start
            };
            let depth = domain.depth.max(result.depth);
            result = Parsed::new(
                binder_start..result.expr.span.end,
                Form::Pi(name, domain.share(), result.share()),
                depth,
            )?;
        }
        Ok(result)
    }

    fn operand(&mut self, context: Context) -> Result<Parsed, Diagnostic> {
        let mut expression = if self.eat(".") {
            let start = self.tokens[self.next - 1].span.start;
            let (name, depth) = self.lookup_key()?;
            let end = self.previous_end();
            if let Some(text) = static_text_root(&name.name)
                && let Some(roots) = &mut self.roots
            {
                roots.push((String::from(text), start..start + 1));
                let span = if matches!(&name.name, Identity::Text(_)) {
                    name.span.clone()
                } else {
                    name.span.start..name.span.start + 1
                };
                roots.push((String::from(text), span));
            }
            Parsed::new(start..end, Form::Root(name), depth)?
        } else {
            self.atom(context)?
        };
        while self.eat(".") {
            let (name, key_depth) = self.lookup_key()?;
            let span = expression.expr.span.start..self.previous_end();
            let depth = expression.depth.max(key_depth);
            expression = Parsed::new(span, Form::Project(expression.share(), name), depth)?;
        }
        Ok(expression)
    }

    fn atom(&mut self, context: Context) -> Result<Parsed, Diagnostic> {
        let start = self.token().span.start;
        if self.eat("(") {
            let mut expression = self.expression(Context::EXPRESSION)?;
            self.require(")", "expected ')' after expression")?;
            expression.expr.span = start..self.previous_end();
            return Ok(expression);
        }
        if !context.match_header && self.eat("{") {
            return self.body(start, End::Brace);
        }
        if self.brace_form("$") {
            self.next += 2;
            let level = self.expression(Context::EXPRESSION)?;
            self.require("}", "expected '}' after universe level")?;
            let depth = level.depth;
            return Parsed::new(start..self.previous_end(), Form::Sort(level.share()), depth);
        }
        if self.brace_form("&") {
            self.next += 2;
            return self.record(start, None, 0);
        }
        if self.brace_form("#") {
            self.next += 2;
            return self.enumeration(start, None, 0);
        }
        if self.eat("^") {
            return self.match_expression(start);
        }
        if self.at("#@") || self.at("&@") {
            let record = self.at("&@");
            self.next += 1;
            let (identity, depth) = self.identity()?;
            self.require("{", "expected a body after the type identity")?;
            return if record {
                self.record(start, Some(identity), depth)
            } else {
                self.enumeration(start, Some(identity), depth)
            };
        }
        if self.brace_form("@") && self.punct_at(self.next + 2, "}") {
            self.next += 3;
            return Parsed::new(start..self.previous_end(), Form::Local(self.site(start)), 0);
        }
        if self.eat("_") {
            return Parsed::new(start..self.previous_end(), Form::Hole, 0);
        }
        if is_name(self.token()) {
            let (key, depth) = self.lookup_key()?;
            return Parsed::new(start..self.previous_end(), Form::Var(key), depth);
        }
        let kind = match core::mem::replace(&mut self.tokens[self.next].kind, Kind::Eof) {
            Kind::Literal(value) => Form::Literal(value),
            Kind::Number(text) => Form::Number(text),
            _ => return Err(self.error("expected an expression")),
        };
        self.next += 1;
        Parsed::new(start..self.previous_end(), kind, 0)
    }

    fn site(&self, offset: usize) -> Site {
        Site {
            slot: Rc::default(),
            origin: self.origin.clone(),
            offset,
            path: Rc::default(),
        }
    }

    fn identity(&mut self) -> Result<(Identity, usize), Diagnostic> {
        let offset = if self.at("{") {
            self.previous_end() - 1
        } else {
            self.token().span.start
        };
        if self.eat("{") {
            self.require("}", "expected an empty anonymous identity")?;
            return Ok((Identity::Local(self.site(offset)), 0));
        }
        if self.brace_form("@") && self.punct_at(self.next + 2, "}") {
            self.next += 3;
            return Ok((Identity::Local(self.site(offset)), 0));
        }
        let (key, depth) = self.lookup_key()?;
        Ok((key.name, depth))
    }

    fn record(
        &mut self,
        start: usize,
        identity: Option<Identity>,
        mut depth: usize,
    ) -> Result<Parsed, Diagnostic> {
        let mut fields = Vec::new();
        let mut is_row = identity.is_some();
        while !self.at("}") {
            let (key, key_depth) = self.lookup_key()?;
            depth = depth.max(key_depth);
            if fields.is_empty() && identity.is_none() {
                is_row = self.at(":");
            }
            self.require(
                if is_row { ":" } else { "=" },
                if is_row {
                    "expected ':' in record type"
                } else {
                    "expected '=' in record value"
                },
            )?;
            let value = self.expression(if is_row {
                Context::EXPRESSION.without_ascription()
            } else {
                Context::EXPRESSION
            })?;
            depth = depth.max(value.depth);
            fields.push((key, value.expr));
            if !self.eat(";") {
                break;
            }
        }
        self.require("}", "expected '}' after record fields")?;
        let kind = if is_row {
            Form::Row(identity, fields)
        } else {
            Form::Record(fields)
        };
        Parsed::new(start..self.previous_end(), kind, depth)
    }

    fn enumeration(
        &mut self,
        start: usize,
        identity: Option<Identity>,
        mut depth: usize,
    ) -> Result<Parsed, Diagnostic> {
        let mut constructors = Vec::new();
        while !self.eat("}") {
            let start = self.token().span.start;
            let (key, key_depth) = self.lookup_key()?;
            depth = depth.max(key_depth);
            let signature = if self.eat(":") {
                self.expression(Context::EXPRESSION.without_ascription())?
            } else {
                self.implicit_constructor_signature(start)?
            };
            self.require(";", "expected ';' after constructor")?;
            depth = depth.max(signature.depth);
            constructors.push((key, signature.expr));
        }
        Parsed::new(
            start..self.previous_end(),
            Form::Enum(identity, constructors),
            depth,
        )
    }

    fn implicit_constructor_signature(&mut self, start: usize) -> Result<Parsed, Diagnostic> {
        let parameters = self.parameters()?;
        let end = self.previous_end();
        let mut signature = Parsed::new(start..end, Form::ImplicitResult, 0)?;
        for Parameter {
            start,
            name,
            domain,
        } in parameters.into_iter().rev()
        {
            let depth = domain.depth.max(signature.depth);
            signature = Parsed::new(
                start..end,
                Form::Pi(name, domain.share(), signature.share()),
                depth,
            )?;
        }
        Ok(signature)
    }

    fn pattern_binders(&mut self, depth: &mut usize) -> Result<Vec<PatternBinder>, Diagnostic> {
        let mut binders = Vec::new();
        while self.binder_end(self.next).is_some() {
            if binders.len() == MAX_DEPTH - 1 {
                return Err(depth_error(self.token().span.clone()));
            }
            let grouped = self.eat("(");
            let name = self.binder_name(depth)?;
            let annotation = if grouped {
                self.require(":", "expected ':' in typed pattern binder")?;
                let ty = self.expression(Context::EXPRESSION.without_ascription())?;
                *depth = (*depth).max(ty.depth);
                self.require(")", "expected ')' after typed pattern binder")?;
                Some(ty.expr)
            } else {
                None
            };
            binders.push(PatternBinder { name, annotation });
        }
        Ok(binders)
    }

    fn match_expression(&mut self, start: usize) -> Result<Parsed, Diagnostic> {
        let scrutinee = self.expression(Context::MATCH_HEADER)?;
        let motive = if self.eat(":") {
            Some(self.expression(Context::MATCH_HEADER)?)
        } else {
            None
        };
        self.require("{", "expected '{' before match arms")?;
        let mut depth = scrutinee
            .depth
            .max(motive.as_ref().map_or(0, |expr| expr.depth));
        let mut arms = Vec::new();
        while !self.eat("}") {
            let (key, key_depth) = self.lookup_key()?;
            depth = depth.max(key_depth);
            let binders = self.pattern_binders(&mut depth)?;
            self.require("=>", "expected '=>' after match pattern")?;
            let result = self.expression(Context::EXPRESSION)?;
            self.require(";", "expected ';' after match arm")?;
            depth = depth.max(result.depth);
            arms.push(Arm {
                key,
                binders,
                body: result.expr,
            });
        }
        Parsed::new(
            start..self.previous_end(),
            Form::Match(scrutinee.share(), motive.map(Parsed::share), arms),
            depth,
        )
    }
}

fn static_text_root(name: &Identity) -> Option<&str> {
    match name {
        Identity::Text(text) => Some(text),
        Identity::Computed(expr) => {
            let Form::Apply(head, arg) = &expr.kind else {
                return None;
            };
            let Form::Literal(Literal::Text(text)) = &arg.kind else {
                return None;
            };
            let Form::Project(core, key) = &head.kind else {
                return None;
            };
            let Form::Project(std, field) = &core.kind else {
                return None;
            };
            if matches!((&key.name, &field.name, &std.kind),
                (Identity::Text(key), Identity::Text(field), Form::Root(root))
                if key == "TextSym" && field == "core" && matches!(&root.name, Identity::Text(name) if name == "std"))
            {
                Some(text)
            } else {
                None
            }
        }
        Identity::Local(_) => None,
    }
}

fn is_punct(token: &Token, spelling: &str) -> bool {
    matches!(&token.kind, Kind::Punct(text) if text == spelling)
}

fn is_name(token: &Token) -> bool {
    match &token.kind {
        Kind::Name(_) => true,
        Kind::Punct(text) => matches!(text.as_str(), "#" | "&" | "$" | "@" | "^" | "&@" | "#@"),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn spelling(key: &Key) -> &str {
        let Identity::Text(name) = &key.name else {
            panic!("{key:?}")
        };
        name
    }

    #[test]
    fn projection_and_application() {
        let tree = parse(".f .g x.y (.z)").unwrap();
        let Form::Apply(function, last) = tree.kind else {
            panic!("{tree:?}")
        };
        assert!(matches!(&last.kind, Form::Root(name) if spelling(name) == "z"));
        let Form::Apply(function, argument) = &function.kind else {
            panic!("{function:?}")
        };
        assert!(matches!(&argument.kind, Form::Project(base, name)
            if spelling(name) == "y" && matches!(&base.kind, Form::Var(name) if spelling(name) == "x")));
        assert!(matches!(&function.kind, Form::Project(base, name)
            if spelling(name) == "g" && matches!(&base.kind, Form::Root(name) if spelling(name) == "f")));
    }

    #[test]
    fn annotations_and_curried_lambdas() {
        let tree =
            parse("f : \\ (A : $ { 0 }) -> A -> A = \\ (A : $ { 0 }) (x : A) -> A = x; f").unwrap();
        let Form::Block(bindings, Some(_)) = tree.kind else {
            panic!("{tree:?}")
        };
        let [Binding::Define(Some(name), Some(annotation), function)] = bindings.as_slice() else {
            panic!("{bindings:?}")
        };
        assert_eq!(spelling(name), "f");
        assert!(matches!(&annotation.kind, Form::Pi(Some(name), _, codomain)
            if spelling(name) == "A" && matches!(&codomain.kind, Form::Pi(None, _, _))));
        let Form::Lambda(parameters, result, body) = &function.kind else {
            panic!("{function:?}")
        };
        let [(Some(a), _), (Some(x), domain)] = parameters.as_slice() else {
            panic!("{parameters:?}")
        };
        assert_eq!(spelling(a), "A");
        assert_eq!(spelling(x), "x");
        assert!(matches!(&domain.kind, Form::Var(key) if spelling(key) == spelling(a)));
        assert!(matches!(&result.kind, Form::Var(key) if spelling(key) == spelling(a)));
        assert!(matches!(&body.kind, Form::Var(key) if spelling(key) == spelling(x)));
    }

    #[test]
    fn record_literal_and_selection() {
        let source = concat!(
            "&{ ... } = .machine; &{ ",
            "\x60}\x60 = name; keep; _ = \x60_\x60; skip = _ } = r; ",
            "&{ \x60...\x60 = &{ \x60->\x60 : U32 }; \x60}\x60 = name }"
        );
        let tree = parse(source).unwrap();
        let Form::Block(bindings, Some(result)) = tree.kind else {
            panic!("{tree:?}")
        };
        let [Binding::Open(None, root), Binding::Open(Some(selectors), _)] = bindings.as_slice()
        else {
            panic!("{bindings:?}")
        };
        assert!(matches!(&root.kind, Form::Root(name) if spelling(name) == "machine"));
        assert_eq!(
            selectors
                .iter()
                .map(|(key, name, _)| (
                    spelling(key),
                    match name {
                        Target::Named(n) => Some(spelling(n)),
                        Target::Same => Some(spelling(key)),
                        Target::Discard => None,
                    }
                ))
                .collect::<Vec<_>>(),
            [
                ("}", Some("name")),
                ("keep", Some("keep")),
                ("_", Some("_")),
                ("skip", None)
            ],
        );
        let Form::Record(fields) = &result.kind else {
            panic!("{result:?}")
        };
        assert_eq!(spelling(&fields[0].0), "...");
        assert!(
            matches!(&fields[0].1.kind, Form::Row(None, fields) if spelling(&fields[0].0) == "->")
        );
        assert_eq!(spelling(&fields[1].0), "}");
    }

    #[test]
    fn nullary_families_keep_constructor_keys() {
        let tree = parse("#{ Idle; `}`; ^; }").unwrap();
        let Form::Enum(None, constructors) = tree.kind else {
            panic!("{tree:?}");
        };
        let keys = constructors
            .iter()
            .map(|(key, _)| spelling(key))
            .collect::<Vec<_>>();
        assert_eq!(keys, ["Idle", "}", "^"]);
        assert!(
            constructors
                .iter()
                .all(|(_, sig)| matches!(sig.kind, Form::ImplicitResult))
        );
        assert!(matches!(parse("#{}").unwrap().kind, Form::Enum(None, keys) if keys.is_empty()));
    }

    #[test]
    fn constructor_signatures() {
        let tree = parse("#{ Next : Unary -> Unary; Keep(x : A)(_ : P x); }").unwrap();
        let Form::Enum(None, constructors) = tree.kind else {
            panic!("{tree:?}");
        };
        assert_eq!(spelling(&constructors[0].0), "Next");
        assert!(
            matches!(&constructors[0].1.kind, Form::Pi(None, _, codomain)
            if matches!(&codomain.kind, Form::Var(name) if spelling(name) == "Unary"))
        );
        assert_eq!(spelling(&constructors[1].0), "Keep");
        assert!(
            matches!(&constructors[1].1.kind, Form::Pi(Some(name), _, codomain)
            if spelling(name) == "x" && matches!(&codomain.kind, Form::Pi(None, _, result)
                if matches!(result.kind, Form::ImplicitResult)))
        );
    }

    #[test]
    fn nested_match_headers_and_projection() {
        let tree = parse("^ ^ b { True => &{ & = c }; }.& { `=>` => { 7 }; }").unwrap();
        let Form::Match(scrutinee, None, arms) = tree.kind else {
            panic!("{tree:?}");
        };
        assert!(matches!(&scrutinee.kind, Form::Project(inner, key)
            if spelling(key) == "&" && matches!(&inner.kind, Form::Match(_, None, arms) if spelling(&arms[0].key) == "True")));
        assert_eq!(spelling(&arms[0].key), "=>");
        assert!(matches!(arms[0].body.kind, Form::Block(_, Some(_))));

        assert!(parse("^ r.`@` { C => 7; }").is_ok());
        assert!(parse("^ f ({ x }) { C => 7; }").is_ok());
        assert!(parse("^ f { x } { C => 7; }").is_err());
        assert!(parse("^ { x } { C => 7; }").is_err());
    }

    #[test]
    fn match_application_and_lambda_in_an_annotation() {
        let tree = parse("f ^ s { C => g; } x").unwrap();
        assert!(matches!(tree.kind, Form::Apply(left, right)
            if matches!(&right.kind, Form::Var(name) if spelling(name) == "x")
                && matches!(&left.kind, Form::Apply(_, arg) if matches!(arg.kind, Form::Match(_, None, _)))));

        let tree = parse("picked : ^ test \\ (_ : N) -> B = ({ b }) { True => N; } = 17;").unwrap();
        let Form::Block(bindings, None) = tree.kind else {
            panic!("{tree:?}");
        };
        let [Binding::Define(_, Some(annotation), init)] = bindings.as_slice() else {
            panic!("{bindings:?}");
        };
        assert!(matches!(&annotation.kind, Form::Match(scrutinee, None, _)
            if matches!(&scrutinee.kind, Form::Apply(_, lambda)
                if matches!(&lambda.kind, Form::Lambda(params, _, body)
                    if matches!(params.as_slice(), [(None, _)]) && matches!(&body.kind, Form::Block(_, Some(_)))))));
        assert!(matches!(&init.kind, Form::Number(text) if text == "17"));
    }

    #[test]
    fn match_motives_and_pattern_binders() {
        let tree = parse("^ ^ a : ^ m { K => P; } { A => x; } : Q { B _ `_` y => y; }").unwrap();
        let Form::Match(scrutinee, Some(motive), arms) = tree.kind else {
            panic!("{tree:?}");
        };
        assert!(matches!(&scrutinee.kind, Form::Match(_, Some(prior), _)
            if matches!(&prior.kind, Form::Match(_, None, _))));
        assert!(matches!(&motive.kind, Form::Var(name) if spelling(name) == "Q"));
        assert_eq!(spelling(&arms[0].key), "B");
        assert_eq!(
            arms[0]
                .binders
                .iter()
                .map(|k| k.name.as_ref().map(spelling))
                .collect::<Vec<_>>(),
            [None, Some("_"), Some("y")]
        );
    }

    #[test]
    fn standalone_constructor_bindings() {
        let tree = parse("Only = x; `_` _ y = f z; y").unwrap();
        let Form::Block(bindings, Some(_)) = tree.kind else {
            panic!("{tree:?}");
        };
        let [
            Binding::Define(Some(a), _, _),
            Binding::Destructure(b, binders, _),
        ] = bindings.as_slice()
        else {
            panic!("{bindings:?}");
        };
        assert_eq!(spelling(a), "Only");
        assert_eq!(spelling(b), "_");
        assert!(binders[0].name.is_none());
        assert_eq!(spelling(binders[1].name.as_ref().unwrap()), "y");
        assert!(matches!(parse("Ctor(x)").unwrap().kind, Form::Apply(_, _)));
        assert!(parse("^ n { Zero => 0; S x => x; }").is_ok());
        assert!(parse("Wrap\nrow = value; row").is_ok());
        assert!(parse("Pack T @{ key } = value; T").is_ok());
        assert!(parse("^ n { S(x) => x; }").is_err());
        assert!(parse("Wrap(row) = value; row").is_err());
    }

    #[test]
    fn parses_inductive_book_fixtures() {
        for source in [
            include_str!("../../book/src/examples/closed-identity.sigmal"),
            include_str!("../../book/src/examples/unit-elimination.sigmal"),
            include_str!("../../book/src/examples/match-headers.sigmal"),
        ] {
            parse(source).unwrap();
        }
    }

    #[test]
    fn match_delimiters() {
        assert!(parse("^ r.@ { k } { C => 7; }").is_ok());
        for source in [
            "#{ C }",
            "#{ C(); }",
            "^ b",
            "^ b : { C => 7; }",
            "^ b { C => 7 }",
            "^ b { C() => 7; }",
        ] {
            assert_eq!(
                parse(source).unwrap_err().kind,
                crate::ErrorKind::Invalid,
                "{source}"
            );
        }
    }

    #[test]
    fn default_discard_and_constructor_bindings_are_distinct() {
        let source = "_ = f _; _ Nat = 3; _ ({ A = Nat; A }) = 7; `_` x = y; f _ (T)";
        let Form::Block(bindings, Some(result)) = parse(source).unwrap().kind else {
            panic!()
        };
        assert!(matches!(
            &bindings[..],
            [
                Binding::Define(None, None, _),
                Binding::Register(_, _, _),
                Binding::Register(_, _, _),
                Binding::Destructure(_, _, _)
            ]
        ));
        let Form::Apply(f, _) = &result.kind else {
            panic!()
        };
        assert!(matches!(&f.kind, Form::Apply(_, x) if matches!(x.kind, Form::Hole)));
        assert!(parse("_ ^ b { True => Nat; False => Nat; } = 7; _").is_ok());
        assert!(parse("_ \\ (x : T) -> T = x").is_ok());
    }

    #[test]
    fn rejects_unfinished_and_unsupported_forms() {
        for source in [
            "{ x = 1 }",
            "{ 1; }",
            "&{ x : A; y = 0 }",
            "&{ ... }",
            "x.",
            "\\ -> A",
            "_ () = a;",
            "_ (A) = a",
            "Ctor(x,) = y;",
            "&{} = r;",
            "f r.@{}",
        ] {
            assert!(parse(source).is_err(), "{source}");
        }
        assert!(parse("f r.@ { k }").is_ok());
        assert!(parse("f r.@ ({ k })").is_ok());
        assert!(parse("f `=`").is_ok());
        assert!(parse("_ (A, B) = a;").is_ok());
        assert!(parse("(x : A -> B)").is_ok());
        assert!(parse("(x : A : B)").is_err());
    }

    #[test]
    fn limits_deep_spines_and_groups() {
        assert!(parse(&(String::from("a") + &".b".repeat(62))).is_ok());
        assert!(parse(&(String::from("a") + &".b".repeat(63))).is_err());
        for source in [
            "r.@{".repeat(MAX_DEPTH) + "k" + &"}".repeat(MAX_DEPTH),
            "f x ".repeat(MAX_DEPTH),
            ".root".repeat(MAX_DEPTH + 1),
            "A -> ".repeat(MAX_DEPTH) + "A",
            "(".repeat(MAX_DEPTH + 1) + "x" + &")".repeat(MAX_DEPTH + 1),
            String::from("#{ Big") + &"(x : A)".repeat(MAX_DEPTH) + "; }",
            String::from("^ s { Big") + &" x".repeat(MAX_DEPTH) + " => x; }",
        ] {
            assert!(parse(&source).is_err(), "{source}");
        }
    }

    #[test]
    fn sigmal_item_parser_agrees_on_expression_trees() {
        fn flatten(expr: &Expr, tokens: &[Token], out: &mut Vec<(u8, u64, u64)>) {
            let (kind, span) = match &expr.kind {
                Form::Var(key) => (
                    if spelling(key)
                        .as_bytes()
                        .first()
                        .is_some_and(|c| c.is_ascii_alphanumeric() || *c == b'_')
                    {
                        1
                    } else {
                        3
                    },
                    &key.span,
                ),
                Form::Number(_) => (
                    2,
                    &tokens
                        .iter()
                        .find(|token| {
                            matches!(&token.kind, Kind::Number(_))
                                && expr.span.start <= token.span.start
                                && token.span.end <= expr.span.end
                        })
                        .expect("number token inside its expression")
                        .span,
                ),
                Form::Apply(left, right) => {
                    flatten(left, tokens, out);
                    flatten(right, tokens, out);
                    (4, &expr.span)
                }
                Form::Project(receiver, key) => {
                    flatten(receiver, tokens, out);
                    out.push((15, key.span.start as u64, key.span.end as u64));
                    return;
                }
                Form::Pi(None, domain, codomain) => {
                    flatten(domain, tokens, out);
                    flatten(codomain, tokens, out);
                    (5, &expr.span)
                }
                Form::Lambda(params, result, body) => {
                    for (name, domain) in params {
                        let Some(binder) = name else {
                            panic!("expected a named parameter: {expr:?}");
                        };
                        flatten(domain, tokens, out);
                        out.push((6, binder.span.start as u64, binder.span.end as u64));
                    }
                    flatten(result, tokens, out);
                    flatten(body, tokens, out);
                    let lambda_start = tokens
                        .iter()
                        .find(|token| {
                            token.span.start >= expr.span.start
                                && matches!(&token.kind, Kind::Punct(p) if p == "\\")
                        })
                        .expect("lambda introducer")
                        .span
                        .start;
                    if params.len() == 1 {
                        out.push((7, expr.span.start as u64, expr.span.end as u64));
                    } else {
                        out.push((7, lambda_start as u64, body.span.end as u64));
                    }
                    for (index, (name, _)) in params[..params.len() - 1].iter().enumerate().rev() {
                        let binder = name.as_ref().unwrap();
                        let grouped_outer = index == 0 && lambda_start != expr.span.start;
                        out.push((
                            7,
                            if grouped_outer {
                                expr.span.start as u64
                            } else {
                                binder.span.start as u64
                            },
                            if grouped_outer {
                                expr.span.end as u64
                            } else {
                                body.span.end as u64
                            },
                        ));
                    }
                    return;
                }
                Form::Match(subject, None, arms) => {
                    flatten(subject, tokens, out);
                    for (index, arm) in arms.iter().enumerate() {
                        out.push((
                            if index == 0 { 12 } else { 13 },
                            arm.key.span.start as u64,
                            arm.key.span.end as u64,
                        ));
                        for binder in &arm.binders {
                            assert!(binder.annotation.is_none());
                            let name = binder.name.as_ref().expect("bare pattern binder");
                            out.push((6, name.span.start as u64, name.span.end as u64));
                        }
                        flatten(&arm.body, tokens, out);
                        for binder in arm.binders.iter().rev() {
                            let name = binder.name.as_ref().unwrap();
                            out.push((7, name.span.start as u64, arm.body.span.end as u64));
                        }
                    }
                    out.push((14, expr.span.start as u64, expr.span.end as u64));
                    return;
                }
                _ => panic!("unexpected expression: {expr:?}"),
            };
            out.push((kind, span.start as u64, span.end as u64));
        }

        let mut compiler = crate::Compiler::new();
        compiler.limits.steps = 10_000_000;
        compiler.limits.nodes = 1_000_000;
        let checked = compiler
            .check(include_bytes!(
                "../../book/src/examples/program-item-parse.sigmal"
            ))
            .unwrap();
        let scanner = compiler
            .check(include_bytes!(
                "../../book/src/examples/program-token-seed.sigmal"
            ))
            .unwrap();
        for source in [
            "f x y",
            "a.b.c",
            "a .b .c",
            "f a.b.c 0",
            "a.b.c x",
            "^ a.b.c { One => 1; }",
            "f (x y)",
            "(f x) y",
            "((f))",
            "((f x))",
            "f (x) y",
            "f (1)",
            "a + b",
            "a & b",
            "a # b",
            "a $ b",
            "a @ b",
            "+ x",
            "123",
            "((123))",
            "A -> B",
            "A -> B -> C",
            "\\ (x : Nat) -> Nat = x",
            "\\ (x : Nat) (y : Nat) -> Nat = x",
            "\\ (x : Nat) (y : Nat) -> Nat = y",
            "\\ (x : Nat) (y : Nat) (z : Nat) -> Nat = x",
            "(\\ (x : Nat) (y : Nat) -> Nat = x) 1 2",
            "((\\ (x : Nat) (y : Nat) (z : Nat) -> Nat = x))",
            "f \\ (x : Nat) (y : Nat) -> Nat = x",
            "\\ (f : Nat -> Nat) -> Nat = f 0",
            "(\\ (x : A) -> B = x) 0",
            "f \\ (x : A) -> B = g x",
            "A -> \\ (x : A) -> B = x",
            "\\ (x : A) -> B = \\ (y : C) -> D = x",
            "\\ (x : \\ (y : A) -> B = y) -> C = x",
            "^ x { One => 1; }",
            "^ x { One => 1; Two => 2; Three => 3; }",
            "^ x { Node a b c => c; }",
            "^ x { One => 1; Two => ^ y { Red => 2; Blue => 3; }; Three => 4; }",
            "^ x { Some y => \\ (z : Nat) -> Nat = y; }",
        ] {
            let tokens = lex(source).unwrap();
            let mut session = scanner.session().unwrap();
            let mut input = Vec::new();
            for chunk in source.as_bytes().chunks(16) {
                let mut frame = Vec::with_capacity(chunk.len() + 1);
                frame.push(1);
                frame.extend_from_slice(chunk);
                input.extend(session.step(&frame).unwrap().unwrap());
            }
            input.extend(session.step(&[0]).unwrap().unwrap());
            let output = checked
                .eval_program_with_words(&input, &[(tokens.len() + 1) as u32])
                .unwrap_or_else(|error| panic!("{source:?}: {error:?}"))
                .unwrap();
            let (records, remainder) = output.as_chunks::<17>();
            assert!(remainder.is_empty());
            let actual = records
                .iter()
                .map(|row| {
                    (
                        row[0],
                        u64::from_le_bytes(row[1..9].try_into().unwrap()),
                        u64::from_le_bytes(row[9..17].try_into().unwrap()),
                    )
                })
                .collect::<Vec<_>>();
            let mut expected = Vec::new();
            flatten(&parse(source).unwrap(), &tokens, &mut expected);
            assert_eq!(actual, expected, "{source:?}");
        }
        for (source, code) in [
            ("\\ (x : N) -> N)", 1),
            ("(\\ (x : N) -> N", 1),
            ("(\\ (x : N) -> N)", 2),
            ("(\\ (x : N) -> N = \\ (y : N) -> N)", 2),
            ("^ b { C => 7 }", 1),
            ("^ b { ; }", 1),
            ("^ b { => 7; }", 1),
            ("^ b { C => 7; ; }", 1),
            ("^ b {}", 2),
        ] {
            let tokens = lex(source).unwrap();
            let mut session = scanner.session().unwrap();
            let mut input = Vec::new();
            for chunk in source.as_bytes().chunks(16) {
                let mut frame = Vec::with_capacity(chunk.len() + 1);
                frame.push(1);
                frame.extend_from_slice(chunk);
                input.extend(
                    session
                        .step(&frame)
                        .unwrap_or_else(|error| panic!("scanner failed on {source:?}: {error:?}"))
                        .unwrap(),
                );
            }
            input.extend(session.step(&[0]).unwrap().unwrap());
            assert_eq!(
                checked
                    .eval_program_with_words(&input, &[(tokens.len() + 1) as u32])
                    .unwrap()
                    .unwrap_err(),
                [code],
                "{source:?}"
            );
        }
        for count in [63, 64] {
            let application = "f ".repeat(count);
            let grouping = "(".repeat(count) + "f" + &")".repeat(count);
            for source in [application, grouping] {
                assert_eq!(parse(&source).is_ok(), count == 63, "{source:?}");
            }
        }
        for count in 60..=64 {
            let right = "f (".repeat(count) + "x" + &")".repeat(count);
            assert_eq!(parse(&right).is_ok(), count < 63, "right {count}");
        }
        for count in [62, 63] {
            let arrows = "A -> ".repeat(count) + "A";
            assert_eq!(parse(&arrows).is_ok(), count == 62, "arrows {count}");
            let grouped = "(".repeat(count) + "A -> B" + &")".repeat(count);
            assert_eq!(parse(&grouped).is_ok(), count == 62, "grouped {count}");
        }
        for count in [31, 32] {
            let mixed = "A -> (".repeat(count) + "A" + &")".repeat(count);
            assert_eq!(parse(&mixed).is_ok(), count == 31, "mixed {count}");
        }
    }

    #[test]
    fn unit_resolver_fixture_targets_match_navigation() {
        for (source, uses) in [
            ("a = 1; a", &[(7, 0)][..]),
            ("+ = 1; +", &[(7, 0)][..]),
            ("& = 1; &", &[(7, 0)][..]),
            ("a = 1; ab = 2; a", &[(15, 0)][..]),
            ("a=1;b=a;b", &[(6, 0), (8, 4)][..]),
            ("a=1; :: note\n a", &[(14, 0)][..]),
            ("f=1;x=2;f x", &[(8, 0), (10, 4)][..]),
            ("f=1;x=2;f (x)", &[(8, 0), (11, 4)][..]),
            (
                "N=1;f=\\ (x : N) -> N = x;f",
                &[(13, 0), (19, 0), (23, 9), (25, 4)][..],
            ),
            ("N=1;x=2;f=\\ (x : N) -> N = x;x", &[(27, 13), (29, 4)][..]),
            (
                "N=1;f=\\ (x : N) -> N = \\ (y : N) -> N = x;f",
                &[(40, 9)][..],
            ),
            (
                "N=1;x=2;f=\\ (x : x) -> x = x;f",
                &[(17, 4), (23, 13), (27, 13)][..],
            ),
            (
                "N=1;x=2;f=(\\ (x : N) -> N = x) x;f",
                &[(28, 14), (31, 4)][..],
            ),
            (
                "N=1;f=\\ (x : N) -> N = (\\ (x : N) -> N = x) x;f",
                &[(41, 27), (44, 9)][..],
            ),
            ("N=1;f=\\ (x : N) -> N = x;x=2;x", &[(29, 25)][..]),
            ("N=1;\\ (x : N) -> N = x", &[(21, 7)][..]),
            (
                "N=1;f=\\ (A : N) -> N = \\ (x : A) -> A = x;f",
                &[(30, 9), (36, 9), (40, 26)][..],
            ),
        ] {
            assert!(parse(source).is_ok(), "{source}");
            for &(at, binder) in uses {
                let target = crate::source_definition_at(source, at).unwrap().unwrap();
                assert_eq!(target.start, binder, "{source} at {at}");
            }
        }
        for (source, at) in [
            ("N=1;f=\\ (x : x) -> N = x;f", 13),
            ("N=1;f=\\ (x : N) -> N = x;x", 25),
            ("N=1;f=\\ (x : \\ (y : N) -> N = y) -> N = y;f", 40),
        ] {
            assert!(parse(source).is_ok(), "{source}");
            assert!(crate::source_definition_at(source, at).unwrap().is_none());
        }
        let compiler = crate::Compiler::new();
        for source in ["a = 1; a", "a = 1;", "^ = 1; 2", "&@ = 1; 2", "#@ = 1; 2"] {
            assert!(compiler.check(source.as_bytes()).is_ok(), "{source}");
        }
        for source in ["x", "x = x;", "a = b; b = 1; a", "a = 1; a = 2; a"] {
            assert!(compiler.check(source.as_bytes()).is_err(), "{source}");
        }
    }
}
