//! Attaches doc comments to definitions, record fields, and constructors.
//! Run with `rustc --edition=2021 --test doc-attachment.rs -o check-docs && ./check-docs`.
// shortcut: reads bare ASCII names, symbol runs, and delimiters only; use the
// frontend's lexer for quoted names and string literals.
#[path = "comment-scanner.rs"]
mod comments;
use comments::{FenceError, Kind, Source};

#[derive(Debug, PartialEq)]
enum Lexeme<'a> {
    Token(&'a str),
    Doc(&'a str),
}

fn lex(input: &str) -> Vec<Lexeme<'_>> {
    let symbol = |b: u8| b"!#$%&'*+-/<=>?@[]^|~".contains(&b);
    let word = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    let (mut out, mut at) = (Vec::new(), 0);
    while let Some(&b) = input.as_bytes().get(at) {
        let rest = &input[at..];
        let run = |f: &dyn Fn(u8) -> bool| rest.bytes().take_while(|b| f(*b)).count();
        let n = if b.is_ascii_whitespace() {
            1
        } else if rest.starts_with("::") {
            let mut src = Source { chars: rest.chars().map(Ok::<_, FenceError>).peekable(), offset: at };
            let Ok((kind, text)) = src.at_colon() else { panic!("unterminated comment") };
            if matches!(kind, Kind::DocLine | Kind::DocBlock) {
                out.push(Lexeme::Doc(input[text].trim()));
            }
            src.offset - at
        } else {
            let n = if rest.starts_with("...") {
                3
            } else if word(b) {
                run(&word)
            } else if symbol(b) {
                run(&symbol)
            } else {
                assert!(b"\\.{}():;,".contains(&b), "unsupported byte {b}");
                1
            };
            out.push(Lexeme::Token(&rest[..n]));
            n
        };
        at += n;
    }
    out
}

#[derive(Clone, Copy, PartialEq)]
enum Brace {
    Body,    // a block: named definitions take documentation
    Entries, // a record or inductive body: every keyed entry takes documentation
    Other,   // match arms, symbol injections, and universe levels
}

/// Returns each documented item's name with its comments in source order.
fn attach(input: &str) -> Vec<(String, Vec<String>)> {
    let lexemes = lex(input);
    let tokens: Vec<&str> = lexemes.iter().filter_map(|l| match l { Lexeme::Token(t) => Some(*t), _ => None }).collect();
    let name = |t: &str| t.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') && t != "_";
    let (mut out, mut pending, mut index) = (Vec::new(), Vec::new(), 0usize);
    let mut stack = vec![Brace::Body];
    let (mut item_start, mut match_headers, mut nominal) = (true, Vec::new(), false);
    for lexeme in &lexemes {
        let token = match lexeme {
            Lexeme::Doc(text) => {
                pending.push(text.to_string());
                continue;
            }
            Lexeme::Token(token) => *token,
        };
        let (previous, next) = (index.checked_sub(1).map(|i| tokens[i]), tokens.get(index + 1).copied());
        index += 1;
        let documented = item_start && name(token) && match stack.last() {
            Some(Brace::Body) => matches!(next, Some(":" | "=")),
            Some(Brace::Entries) => true,
            _ => false,
        };
        if documented && !pending.is_empty() {
            out.push((token.to_string(), std::mem::take(&mut pending)));
        }
        pending.clear();
        item_start = false;
        match token {
            "^" => match_headers.push(stack.len()),
            "&@" | "#@" => nominal = true,
            "{" => {
                let arms = match_headers.last() == Some(&stack.len());
                stack.push(match previous {
                    Some("&" | "#") => Brace::Entries,
                    Some("@" | "$" | "&@" | "#@") => Brace::Other,
                    _ if nominal => Brace::Entries,
                    _ if arms => Brace::Other,
                    _ => Brace::Body,
                });
                if arms && *stack.last().unwrap() == Brace::Other && !matches!(previous, Some("@" | "$")) {
                    match_headers.pop();
                }
                if *stack.last().unwrap() == Brace::Entries {
                    nominal = false;
                }
                item_start = true;
            }
            "}" => {
                stack.pop();
            }
            ";" => item_start = true,
            _ => {}
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn docs(input: &str) -> Vec<(String, Vec<String>)> {
        attach(input)
    }

    fn item(name: &str, comments: &[&str]) -> (String, Vec<String>) {
        (name.into(), comments.iter().map(|c| c.to_string()).collect())
    }

    #[test]
    fn two_bindings_with_one_name() {
        let found = docs(include_str!("binding-docs.sigmal"));
        let expected = [
            item("b", &["Result of the inner calculation.", "Uses the inner binding of `a`."]),
            item("b", &["Local copy of `a`."]),
        ];
        assert_eq!(found, expected);
        let moved = include_str!("binding-docs.sigmal").replace("a = 1; :::", "a = 1;\n:::");
        assert_eq!(docs(&moved), expected);
        assert!(docs("a = 1 ::[[ before the semicolon ]]:: ; b = 2;").is_empty());
    }

    const TYPES: &str = "
        ::: A point on the grid.
        Point = &{
            ::: Distance to the east.
            x : Nat;
            y : Nat; ::: Not a comment on y.
        };
        Shape = \\ (A : $ { 0 }) -> $ { 0 } = #{
            ::[[ No extent. ]]::
            Empty;
            ::: One corner and a size.
            Box(corner : Point)(size : A);
        };
        Tagged = &@ Item { ::: The payload.
            Wrap : Nat; };
        origin = &{ ::: Starts at zero.
            x = 0; y = 0; };
        area = \\ (s : Shape Nat) -> Nat = ^ s {
            ::: Arms take no documentation.
            Empty => 0;
            Box(_, size) => { ::: The local result.
                r = size; r };
        };
        ::: Before a discard.
        _ = area;
        ::: Before the final expression.
        origin
    ";

    #[test]
    fn fields_and_constructors() {
        assert_eq!(
            docs(TYPES),
            [
                item("Point", &["A point on the grid."]),
                item("x", &["Distance to the east."]),
                item("Empty", &["No extent."]),
                item("Box", &["One corner and a size."]),
                item("Wrap", &["The payload."]),
                item("x", &["Starts at zero."]),
                item("r", &["The local result."]),
            ]
        );
    }

    #[test]
    fn retained_text() {
        let all = lex(TYPES).into_iter().filter(|l| matches!(l, Lexeme::Doc(_))).count();
        assert_eq!(all, 11);
    }
}
