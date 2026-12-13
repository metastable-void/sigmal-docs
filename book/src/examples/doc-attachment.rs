//! Attaches doc comments to definitions, record fields, and constructors.
//! Run with `rustc --edition=2021 --test doc-attachment.rs -o check-docs && ./check-docs`.
extern crate alloc;
#[path = "comment-scanner.rs"]
mod comments;
#[allow(dead_code)]
#[path = "reader-tokens.rs"]
mod lexer;
#[path = "quoted-token.rs"]
mod quotes;

use lexer::{name, scan, Checked, Diagnostic, Token};
use std::ops::Range;

#[derive(Debug)]
struct Doc<'a> {
    text: Range<usize>,
    item: Option<Token<'a>>,
}

#[derive(Clone, Copy, PartialEq)]
enum Scope {
    Body,
    Constructors,
    Selection,
}

fn closing_braces(tokens: &[Token<'_>]) -> Checked<Vec<usize>> {
    let mut close = vec![0; tokens.len()];
    let mut stack = Vec::new();
    for (i, t) in tokens.iter().enumerate() {
        match t.text {
            "{" => stack.push(i),
            "}" => {
                let open = stack
                    .pop()
                    .ok_or_else(|| t.error("unexpected closing brace"))?;
                close[open] = i;
            }
            _ => {}
        }
    }
    if let Some(open) = stack.pop() {
        return Err(tokens[open].error("unclosed brace"));
    }
    Ok(close)
}

fn quoted_len(input: &str, start: usize) -> Checked<Option<usize>> {
    let mut src = quotes::source([input.as_bytes()].into_iter(), false);
    let result = src.take().and_then(|first| {
        let Some(first) = first else { return Ok(None) };
        let Some(form) = src.quote_after(first)? else {
            return Ok(None);
        };
        src.quoted(form, |_| {})?;
        Ok(Some(src.offset))
    });
    result.map_err(|error| Diagnostic {
        range: start..start + src.offset,
        message: format!("invalid quoted token ({error:?})"),
    })
}

// shortcut: recognize item starts for bare ASCII and quoted names here until a full parser supplies them.
fn items(tokens: &[Token<'_>]) -> Checked<Vec<bool>> {
    let close = closing_braces(tokens)?;
    let at = |i| tokens.get(i).map(|t: &Token| t.text);
    let after_key = |i| {
        if at(i) == Some("@") && at(i + 1) == Some("{") {
            close[i + 1] + 1
        } else {
            i + 1
        }
    };
    let mut starts = vec![false; tokens.len()];
    let mut scopes = vec![Scope::Body; tokens.len()];
    let mut stack = vec![Scope::Body];
    for (i, t) in tokens.iter().enumerate() {
        let prev = i.checked_sub(1).and_then(at);
        let first = matches!(prev, None | Some("{" | ";"));
        let scope = *stack.last().unwrap();
        if first
            && (t.text.starts_with('`') || (name(t.text) && !t.text.ends_with('"')))
            && scope != Scope::Selection
            && (scope == Scope::Constructors || matches!(at(after_key(i)), Some(":" | "=")))
        {
            starts[i] = true;
            continue;
        }
        match t.text {
            "{" => stack.push(scopes[i]),
            "}" => {
                stack.pop();
            }
            "&" if first && at(i + 1) == Some("{") && at(close[i + 1] + 1) == Some("=") => {
                scopes[i + 1] = Scope::Selection;
            }
            "#" | "#@" if prev != Some(".") => {
                let body = match (t.text, at(i + 1)) {
                    ("#", _) => i + 1,
                    ("#@", Some("{")) => close[i + 1] + 1,
                    _ => after_key(i + 1),
                };
                if at(body) == Some("{") {
                    scopes[body] = Scope::Constructors;
                }
            }
            _ => {}
        }
    }
    Ok(starts)
}

fn attach(input: &str) -> Checked<Vec<Doc<'_>>> {
    let mut docs = Vec::new();
    let tokens = scan(input, |index, text| docs.push((index, text)), quoted_len)?;
    let starts = items(&tokens)?;
    Ok(docs
        .into_iter()
        .map(|(i, text)| Doc {
            text,
            item: tokens.get(i).filter(|_| starts[i]).copied(),
        })
        .collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn docs(input: &str) -> Vec<(String, Vec<String>)> {
        let mut groups = Vec::new();
        let mut last = None;
        for doc in attach(input).unwrap() {
            let Some(t) = doc.item else { continue };
            if last != Some(t.start) {
                groups.push(item(t.text, &[]));
                last = Some(t.start);
            }
            groups
                .last_mut()
                .unwrap()
                .1
                .push(input[doc.text].trim().into());
        }
        groups
    }

    fn item(name: &str, comments: &[&str]) -> (String, Vec<String>) {
        (
            name.into(),
            comments.iter().map(|c| c.to_string()).collect(),
        )
    }

    #[test]
    fn two_bindings_with_one_name() {
        let found = docs(include_str!("binding-docs.sigmal"));
        let expected = [
            item(
                "b",
                &[
                    "Result of the inner calculation.",
                    "Uses the inner binding of `a`.",
                ],
            ),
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
        let all = attach(TYPES).unwrap().len();
        assert_eq!(all, 11);
    }

    #[test]
    fn bare_symbols() {
        assert_eq!(
            docs("::: add\n+ = f; ::: other\n->> = g; ::: key\n^ = k;"),
            [
                item("+", &["add"]),
                item("->>", &["other"]),
                item("^", &["key"])
            ]
        );
    }

    #[test]
    fn pattern_and_match_arms_are_not_fields() {
        let input = "&{ ::: selector\nx; } = r; ^ r.& { ::: arm\nC => 7; }";
        assert!(docs(input).is_empty());
    }

    #[test]
    fn delimiters_in_names_and_strings() {
        let input = r#"::: visible
`:::` = &{ ::: label
`{` = "::: hidden"; `;` = b"::: hidden"; `=` = c"::: hidden"; };
::: discard
_ = 0; ::: value
`_` = `:::`.`{`; `_`"#;
        let found = attach(input).unwrap();
        assert_eq!(found.len(), 4);
        assert_eq!(found[1].item.unwrap().start, input.find("`{`").unwrap());
        assert_eq!(
            docs(input),
            [
                item("`:::`", &["visible"]),
                item("`{`", &["label"]),
                item("`_`", &["value"]),
            ]
        );
        assert!(attach(include_str!("quoted-keys.sigmal"))
            .unwrap()
            .is_empty());
    }

    #[test]
    fn quoted_names_keep_their_source_spelling() {
        for key in ["``", "`;`", "`=`", "`\\u{7b}`", "`a\\`:::b`", "`µ\n}`"] {
            let input = format!("::: entry\nK = #{{ ::: variant\n{key}; }};");
            assert_eq!(
                docs(&input),
                [item("K", &["entry"]), item(key, &["variant"])]
            );
        }
        for literal in [r#""x""#, r#"b"x""#, r#"c"x""#] {
            assert!(docs(&format!("::: text\n{literal} : T")).is_empty());
        }
    }

    #[test]
    fn invalid_quote_and_limited_reader() {
        let input = "::: µ\n`::: unfinished";
        let err = attach(input).unwrap_err();
        assert_eq!(&input[err.range], "`::: unfinished");
        for input in [r#"b"\u{41}""#, r#"c"\0""#, r#"`\x41`"#] {
            assert!(attach(input).is_err());
        }
        for input in ["`x`", r#""x""#, r#"b"x""#, r#"c"x""#] {
            let start = input.find(['"', '`']).unwrap();
            assert_eq!(lexer::tokens(input).unwrap_err().range, start..start + 1);
        }
    }

    #[test]
    fn misplaced_marker_and_unterminated_block() {
        for input in ["\u{feff}\u{feff}x", "x \u{feff} y", "::: doc\n\u{feff}name"] {
            let error = attach(input).unwrap_err();
            assert_eq!(error.range.start, input.rfind('\u{feff}').unwrap());
            assert_eq!(&input[error.range], "\u{feff}");
        }
        let input = "x = 1; ::[[ unfinished";
        let error = attach(input).unwrap_err();
        assert_eq!(error.message, "unterminated block comment");
        assert_eq!(&input[error.range], "::[[ unfinished");
    }

    #[test]
    fn exact_comment_and_binding_locations() {
        let input = "\u{feff}:::µ🦀\r\nb = 1; ::[[ \u{feff}µ\r\n ]]:: b ::: tail";
        let docs = attach(input).unwrap();
        assert_eq!(docs.len(), 3);
        assert_eq!(docs[0].text, 6..12);
        assert_eq!(docs[0].item.unwrap().start, 14);
        assert_eq!(&input[docs[1].text.clone()], " \u{feff}µ\r\n ");
        assert_eq!(&input[docs[2].text.clone()], " tail");
        assert!(docs[1..].iter().all(|d| d.item.is_none()));
    }

    #[test]
    fn unicode_whitespace() {
        let spaces = "\t\n\u{b}\u{c}\r \u{85}\u{a0}\u{1680}\u{2000}\u{2001}\u{2002}\u{2003}\
            \u{2004}\u{2005}\u{2006}\u{2007}\u{2008}\u{2009}\u{200a}\u{2028}\u{2029}\u{202f}\u{205f}\u{3000}";
        for c in spaces.chars() {
            let input = format!("\u{feff}:::x\u{85}\u{2028}\u{2029}y\r{c}f{c}x");
            let mut doc = None;
            let ts = scan(&input, |i, text| doc = Some((i, &input[text])), quoted_len).unwrap();
            assert_eq!(doc, Some((0, "x\u{85}\u{2028}\u{2029}y")));
            assert_eq!(ts.len(), 2);
            assert_eq!((ts[0].text, ts[1].text), ("f", "x"));
            assert_eq!(
                docs(&format!("::: name\n{c}f = x;")),
                [item("f", &["name"])]
            );
        }
    }

    #[test]
    fn binding_or_selection() {
        let input = "::: destructure\n&{ ::: selector\nx = local; } = r;
                     ::: wildcard\n&{ ... } = r; ::: ctor\nWrap(v) = r;
                     ::: default\n_ (T) = v; ::: injected\n@{ k } = v;
                     &{ ::: field\nx = local; }";
        assert_eq!(
            docs(input),
            [item("@", &["injected"]), item("x", &["field"])]
        );
    }

    #[test]
    fn keys_and_nominal_bodies() {
        let input = "::: bind\n&@ = f; ::: tag\n#@ = g;
                     S = &@{} { ::: field\n#@ : Nat; };
                     T = #@ Tag { ::: ctor\nReady; };
                     U = #@{} { ::: another\n^; };
                     V = #@ @{ key } { ::: last\nDone; };
                     ^ r.#@ { ::: arm\nC => { ::: inner\nx = 1; x }; }";
        assert_eq!(
            docs(input),
            [
                item("&@", &["bind"]),
                item("#@", &["tag"]),
                item("#@", &["field"]),
                item("Ready", &["ctor"]),
                item("^", &["another"]),
                item("Done", &["last"]),
                item("x", &["inner"]),
            ]
        );
    }

    #[test]
    fn unsupported_or_unbalanced_input() {
        for (input, bad) in [
            ("x = }", "}"),
            ("x = &{ y = 2;", "{"),
            ("a \u{200b} b", "\u{200b}"),
            ("x = \"x", "\"x"),
        ] {
            assert_eq!(&input[attach(input).unwrap_err().range], bad);
        }
    }
}
