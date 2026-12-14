//! Resolve the rational client and compare the Agda inputs with the source.
extern crate alloc;
#[path = "comment-scanner.rs"]
mod comments;
#[path = "reader-tokens.rs"]
mod reader_tokens;

use reader_tokens::{decimal_parts, tokens, Checked, Parser};

// shortcut: ASCII word bindings and one prelude projection, extend for other client shapes.
fn local<'a>(p: &mut Parser<'a>) -> Checked<&'a str> {
    let t = p.identifier()?;
    if t.text
        .starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
    {
        Ok(t.text)
    } else {
        Err(t.error("expected an ASCII word"))
    }
}

fn reference(p: &mut Parser<'_>, scope: &[&str]) -> Checked<usize> {
    let token = p.current();
    let name = local(p)?;
    scope
        .iter()
        .rev()
        .position(|s| *s == name)
        .ok_or_else(|| token.error("unbound name"))
}

fn projection(p: &mut Parser<'_>, scope: &[&str]) -> Checked<String> {
    let index = reference(p, scope)?;
    p.expect(".")?;
    let key = p.identifier()?;
    let field = match key.text {
        "Nat" => 0,
        "Int" => 1,
        "Rat" => 2,
        _ => return Err(key.error("expected a numeric prelude field")),
    };
    Ok(format!("(Get on {field} (var {index}))"))
}

// Keep the written zeros so Agda checks the division by the common factor.
fn number(p: &mut Parser<'_>) -> Checked<(u32, u32)> {
    let t = p.current();
    if t.is_decimal() {
        let (digits, shift) = decimal_parts(t.text);
        if shift < -2 {
            return Err(t.error("more than two decimal places in this fixture"));
        }
        if shift < 0 {
            let m = digits
                .replace(['.', '_'], "")
                .parse::<u8>()
                .map_err(|_| t.error("significand exceeds 255 in this fixture"))?;
            p.expect(t.text)?;
            return Ok((m.into(), (-shift) as u32));
        }
    }
    Ok((p.integer(255)?, 0))
}

fn read(input: &str) -> Checked<String> {
    let stream = tokens(input)?;
    let mut p = Parser {
        rest: &stream,
        end: input.len(),
    };
    let prelude = local(&mut p)?;
    for token in ["=", ".", "std", ".", "core", ".", "prelude", ";"] {
        p.expect(token)?;
    }
    let binding = p.current();
    let function = local(&mut p)?;
    if function == prelude {
        return Err(binding.error("duplicate binding"));
    }
    for token in ["=", "\\", "("] {
        p.expect(token)?;
    }
    let param = local(&mut p)?;
    p.expect(":")?;
    let domain = projection(&mut p, &[prelude])?;
    p.expect(")")?;
    p.expect("->")?;
    let result = projection(&mut p, &[prelude, param])?;
    p.expect("=")?;
    let body = reference(&mut p, &[prelude, param])?;
    p.expect(";")?;
    let head = reference(&mut p, &[prelude, function])?;
    let mut depth = 0usize;
    while p.eat("(") {
        depth += 1;
    }
    let (m, k) = number(&mut p)?;
    for _ in 0..depth {
        p.expect(")")?;
    }
    if !p.rest.is_empty() {
        return Err(p.current().error("unexpected input after the application"));
    }
    Ok(format!(
        "(Lam {domain} {result} (var {body})) (var {head}) {m} {k}"
    ))
}

const CLIENT: &str = include_str!("rational-client.sigmal");

#[test]
fn replay_inputs() {
    let mut cases = String::from(
        "{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}\n\n\
         module RationalExamples where\n\nopen import RationalSource\n\n",
    );
    for (name, literal, n, d) in [
        ("Half", "0.5", 1, 2),
        ("TrailingZero", "0.50", 1, 2),
        ("Exponent", "5e-1", 1, 2),
        ("Other", "0.6", 3, 5),
    ] {
        let term = read(&CLIENT.replace("0.5", literal)).unwrap();
        cases += &format!("module {name} = Expect {term} {n} {d} refl refl\n");
    }
    for (name, from, to) in [
        ("Domain", "p.Rat)", "p.Nat)"),
        ("Result", "-> p.Rat", "-> p.Int"),
        ("Body", "= x;", "= p;"),
        ("Head", "pass 0.5", "p 0.5"),
        (
            "Shadow",
            "(x : p.Rat) -> p.Rat = x",
            "(p : p.Rat) -> p.Rat = p",
        ),
    ] {
        let term = read(&CLIENT.replace(from, to)).unwrap();
        cases += &format!("module {name} = ChangedFunction {term} (λ ())\n");
    }
    assert_eq!(cases, include_str!("RationalExamples.agda"));
}

#[test]
fn lexical_scope_and_exact_scale() {
    let renamed = "lib = .std.core.prelude; f = \\ (y : lib.Rat) -> lib.Rat = y;\n\
                   f (:: fraction\n 0.0_5e+1)";
    assert_eq!(read(renamed).unwrap(), read(CLIENT).unwrap());
    for (a, b) in [("2e1", "20"), ("0xff", "255"), ("0e999", "0")] {
        let term = |s| read(&CLIENT.replace("0.5", s)).unwrap();
        assert_eq!(term(a), term(b));
    }
    let unbound = CLIENT.replace("= x;", "= pass;");
    let error = read(&unbound).unwrap_err();
    assert_eq!(error.message, "unbound name");
    assert_eq!(&unbound[error.range], "pass");
    for (from, to) in [
        (".core", ".other"),
        ("pass =", "p ="),
        ("0.5", "1e-3"),
        ("0.5", "2.56"),
        ("0.5", "0.5more"),
        ("0.5", "0.5 1"),
    ] {
        assert!(read(&CLIENT.replace(from, to)).is_err(), "{to}");
    }
}
