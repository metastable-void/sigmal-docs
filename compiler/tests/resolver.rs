// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind, Lookup, ProviderError};

#[test]
fn keys_survive_lookup_and_chunked_delivery() {
    let compiler = Compiler::new();
    for (source, expected) in [
        (".a.b", 11),
        (".`a.b`", 12),
        (r#".@{ .std.core.TextSym "a.b" }"#, 12),
        (".x", 13),
        (".`x\\0y`", 14),
        (r#".@{ .std.core.BytesSym b"x\x00y" }"#, 15),
        (".@{ .std.core.NatSym 120 }", 16),
    ] {
        for missing in [
            None,
            Some(Lookup::Text("x\0y")),
            Some(Lookup::Bytes(b"x\0y")),
        ] {
            let result = compiler.check_with(source.as_bytes(), None, |lookup, offer| {
                if Some(lookup) == missing {
                    return Err(ProviderError::Missing);
                }
                let bytes: &[u8] = match lookup {
                    Lookup::Text("a") => b"row",
                    Lookup::Text("a.b") => b"12",
                    Lookup::Text("x") => b"13",
                    Lookup::Text("x\0y") => b"14",
                    Lookup::Bytes(b"x\0y") => b"15",
                    Lookup::Nat(120) => b"16",
                    Lookup::Read("row") => b"&{ b = 11; }",
                    Lookup::Read(id) => id.as_bytes(),
                    _ => panic!("{lookup:?}"),
                };
                for &byte in bytes {
                    offer(&[byte])?;
                }
                Ok(())
            });
            if matches!(
                (expected, missing),
                (14, Some(Lookup::Text(_))) | (15, Some(Lookup::Bytes(_)))
            ) {
                assert_eq!(result.unwrap_err().kind, ErrorKind::InputMissing);
            } else {
                assert_eq!(result.unwrap().as_nat(), Some(expected));
            }
        }
    }
}

#[test]
fn a_forwarded_local_key_identifies_its_original_producer() {
    let producer = "\u{feff}first = (@{}); second = @{}; &{ first = first; second = second; }";
    let compiler = Compiler::new();
    let mut first_site = None;
    let mut second_site = None;
    for (pick, expected) in [
        ("KeysA", [7, 11, 7]),
        ("KeysB", [9, 13, 7]),
        ("forward", [13, 7, 7]),
        ("text", [17, 17, 7]),
    ] {
        for (field, n) in ["pick.first", "pick.second", "again.first"]
            .into_iter()
            .zip(expected)
        {
            let entry = format!(".@{{ .{field} }}");
            let value = compiler
                .check_with(entry.as_bytes(), None, |lookup, offer| {
                    let answer = match lookup {
                        Lookup::Text("pick") => pick,
                        Lookup::Text("again") => "KeysA",
                        Lookup::Text("other") => "KeysB",
                        Lookup::Text("first") => "17",
                        Lookup::Read("KeysA" | "KeysB") => producer,
                        Lookup::Read("forward") => {
                            "&{ first = .other.second; second = .again.first; }"
                        }
                        Lookup::Read("text") => {
                            r#"k = .std.core.TextSym "first"; &{ first = k; second = k; }"#
                        }
                        Lookup::Read(id) => id,
                        Lookup::Local {
                            producer: Some(unit),
                            site,
                        } => {
                            if first_site.is_none() && field == "pick.first" {
                                first_site = Some(site.to_vec());
                            }
                            if second_site.is_none() && field == "pick.second" {
                                second_site = Some(site.to_vec());
                            }
                            assert!(!site.is_empty());
                            match (
                                unit,
                                first_site.as_deref() == Some(site),
                                second_site.as_deref() == Some(site),
                            ) {
                                ("KeysA", true, false) => "7",
                                ("KeysA", false, true) => "11",
                                ("KeysB", true, false) => "9",
                                ("KeysB", false, true) => "13",
                                _ => panic!("{lookup:?}"),
                            }
                        }
                        _ => panic!("{lookup:?}"),
                    };
                    offer(answer.as_bytes())?;
                    Ok(())
                })
                .unwrap();
            assert_eq!(value.as_nat(), Some(n), "{entry} via {pick}");
        }
    }
}

#[test]
fn formatting_and_unrelated_siblings_do_not_change_a_local_resolver_key() {
    let lookups = |source: &[u8]| {
        let mut queries = Vec::new();
        let result = Compiler::new()
            .check_with(source, None, |lookup, offer| {
                queries.push(format!("{lookup:?}"));
                let answer: &[u8] = match lookup {
                    Lookup::Local { .. } => b"selected",
                    Lookup::Read("selected") => b"7",
                    _ => panic!("{lookup:?}"),
                };
                offer(answer)?;
                Ok(())
            })
            .unwrap();
        assert_eq!(result.as_nat(), Some(7));
        queries
    };
    assert_eq!(lookups(b"k = @{}; .@{ k }"), lookups(b" k = @{}; .@{ k }"));
    assert_eq!(
        lookups(b"k = @{}; .@{ k }"),
        lookups(b"unused = @{}; k = @{}; .@{ k }")
    );
    assert_eq!(
        lookups(b"{ k = @{}; .@{ k } }"),
        lookups(b"unused = 0; { k = @{}; .@{ k } }")
    );
    assert_eq!(
        lookups(b"x = 0; &{ t; } = &{ t = { s = @{}; s }; }; .@{ t }"),
        lookups(b"@{ .std.core.TextSym \"x\" } = 0; &{ t; } = &{ t = { s = @{}; s }; }; .@{ t }")
    );
    assert_eq!(
        lookups(b"&{ t; } = &{ t = { s = @{}; s }; }; .@{ t }"),
        lookups(b"k = @{}; @{ k } = 0; &{ t; } = &{ t = { s = @{}; s }; }; .@{ t }")
    );
    for prefix in [
        b"_ = 0; ".as_slice(),
        b"_ (.std.core.Nat) = 0; ",
        b"&{ Nat; } = .std.core.prelude; ",
        b"Only = #{ Wrap(x : .std.core.Nat); }; Wrap _ = Only.Wrap 0; ",
    ] {
        let source = [prefix, b"&{ t; } = &{ t = { s = @{}; s }; }; .@{ t }"].concat();
        assert_eq!(
            lookups(b"&{ t; } = &{ t = { s = @{}; s }; }; .@{ t }"),
            lookups(&source),
            "{source:?}"
        );
    }
    assert_eq!(
        lookups(
            br#"r = &{ a = 0; b = 7; };
                &{ @{ { s = @{}; _ = .@{ s }; .std.core.TextSym "b" } } = q; } = r; q"#
        ),
        lookups(
            br#"r = &{ a = 0; b = 7; };
                &{ a; @{ { s = @{}; _ = .@{ s }; .std.core.TextSym "b" } } = q; } = r; q"#
        )
    );
    assert_eq!(
        lookups(
            br#"^ 0 {
                @{ { s = @{}; _ = .@{ s }; .std.core.TextSym "S" } } _ => 7;
                Zero => 7;
            }"#
        ),
        lookups(
            br#"^ 0 {
                Zero => 7;
                @{ { s = @{}; _ = .@{ s }; .std.core.TextSym "S" } } _ => 7;
            }"#
        )
    );
    let two =
        lookups(b"@{ { a = @{}; _ = .@{ a }; a } } = 0; @{ { a = @{}; _ = .@{ a }; a } } = 1; 7");
    assert_eq!(two.len(), 3);
    assert_ne!(two[0], two[2]);
    assert_eq!(
        lookups(b"x = 0; @{ { s = @{}; _ = .@{ s }; s } } = 0; 7"),
        lookups(b"@{ .std.core.TextSym \"x\" } = 0; @{ { s = @{}; _ = .@{ s }; s } } = 0; 7")
    );
}

#[test]
fn site_bearing_positions_keep_distinct_paths() {
    let sites = |source: &[u8]| {
        let mut paths = Vec::new();
        Compiler::new()
            .check_with(source, None, |lookup, offer| {
                match lookup {
                    Lookup::Local { site, .. } => {
                        paths.push(site.to_vec());
                        offer(b"selected")?;
                    }
                    Lookup::Read("selected") => offer(b"7")?,
                    _ => panic!("{lookup:?}"),
                }
                Ok(())
            })
            .unwrap();
        paths
    };
    let body = b"&{ k = t; } = &{ k = { s = @{}; s }; }; \
                 &{ k = u; } = &{ k = { s = @{}; s }; }; \
                 &{ a = .@{ t }; b = .@{ u }; }";
    let original = sites(body);
    assert_eq!(original.len(), 2);
    assert_ne!(original[0], original[1]);
    assert_eq!(original, sites(&[b"_ = 0; ".as_slice(), body].concat()));
    assert_eq!(
        sites(b"&{ k = u; } = &{ k = { s = @{}; s }; }; &{ b = .@{ u }; }"),
        [original[0].clone()]
    );
    assert_eq!(
        original,
        sites(
            b"{ &{ k = t; } = &{ k = { s = @{}; s }; }; \
               { _ = 0; &{ k = u; } = &{ k = { s = @{}; s }; }; \
                 &{ a = .@{ t }; b = .@{ u }; } } }"
        )
    );
    let selectors = sites(
        br#"r = &{ a = 7; b = 8; };
            &{
                @{ { s = @{}; _ = .@{ s }; .std.core.TextSym "a" } } = x;
                @{ { s = @{}; _ = .@{ s }; .std.core.TextSym "b" } } = y;
            } = r;
            &{ x = x; y = y; }"#,
    );
    assert_eq!(selectors.len(), 2);
    assert_ne!(selectors[0], selectors[1]);
    let arms = sites(
        br#"^ 0 {
            @{ { s = @{}; _ = .@{ s }; .std.core.TextSym "Zero" } } => 7;
            @{ { s = @{}; _ = .@{ s }; .std.core.TextSym "S" } } _ => 7;
        }"#,
    );
    assert_eq!(arms.len(), 2);
    assert_ne!(arms[0], arms[1]);
}

#[test]
fn nested_owner_paths_distinguish_own_and_imported_keys() {
    let path = |which: &str, entry: Option<&str>| {
        let source = format!(
            "k = @{{}}; a = .p; b = .q; r = &{{ \
             @{{ k }} = {{ s = @{{}}; s }}; \
             @{{ a }} = {{ s = @{{}}; s }}; \
             @{{ b }} = {{ s = @{{}}; s }}; \
             }}; .@{{ r.@{{ {which} }} }}"
        );
        let mut found = None;
        let result = Compiler::new()
            .check_with(source.as_bytes(), entry, |lookup, offer| {
                let answer: &[u8] = match lookup {
                    Lookup::Text("p") => b"p",
                    Lookup::Text("q") => b"q",
                    Lookup::Read("p" | "q") => b"k = @{}; k",
                    Lookup::Local { producer, site } if producer == entry => {
                        assert!(found.replace(site.to_vec()).is_none());
                        b"selected"
                    }
                    Lookup::Read("selected") => b"7",
                    _ => panic!("{lookup:?}"),
                };
                offer(answer)?;
                Ok(())
            })
            .unwrap();
        assert_eq!(result.as_nat(), Some(7));
        found.unwrap()
    };
    assert_eq!(path("k", None), path("k", Some("entry")));
    assert_ne!(path("k", None), path("a", None));
    assert_ne!(path("a", None), path("b", None));
}

#[test]
fn nested_local_owner_paths_consume_the_checking_budget() {
    let mut source = String::from("k0 = @{};");
    for i in 1..=12 {
        let previous = i - 1;
        source.push_str(&format!(
            "r{i} = &{{ @{{ k{previous} }} = &{{ @{{ k{previous} }} = \
             {{ s = @{{}}; s }}; }}; }}; \
             k{i} = r{i}.@{{ k{previous} }}.@{{ k{previous} }};"
        ));
    }
    source.push_str("k12");
    let mut compiler = Compiler::new();
    compiler.limits.steps = 100_000;
    let error = compiler.check(source.as_bytes()).unwrap_err();
    assert_eq!(error.kind, ErrorKind::Limit);
    assert!(error.message.contains("checking step limit"), "{error:?}");
}

#[test]
fn shadowed_sites_in_nested_result_blocks_have_distinct_resolver_paths() {
    let sites = |source: &str, entry: Option<&str>| {
        let mut paths = Vec::new();
        let result = Compiler::new()
            .check_with(source.as_bytes(), entry, |lookup, offer| {
                let answer: &[u8] = match lookup {
                    Lookup::Local { producer, site } if producer == entry => {
                        paths.push(site.to_vec());
                        if paths.len() == 1 {
                            b"first"
                        } else {
                            b"second"
                        }
                    }
                    Lookup::Read("first") => b"7",
                    Lookup::Read("second") => b"11",
                    _ => panic!("{lookup:?}"),
                };
                offer(answer)?;
                Ok(())
            })
            .unwrap();
        assert_eq!(result.as_nat(), Some(11));
        assert_eq!(paths.len(), 2);
        assert_ne!(paths[0], paths[1]);
        paths
    };
    for entry in [None, Some("U")] {
        for source in [
            "a = @{}; x = .@{ a }; { a = @{}; .@{ a } }",
            "a = @{}; x = .@{ a }; ({ a = @{}; .@{ a } } : .std.core.Nat)",
            "a = @{}; x = .@{ a }; { { a = @{}; .@{ a } } }",
            "a = @{}; x = .@{ a }; { u = 0; { a = @{}; .@{ a } } }",
            "key = .std.core.TextSym \"a\"; @{ key } = @{}; x = .@{ a }; { @{ key } = @{}; .@{ a } }",
            "first = \\ (s : .std.core.Sym) (_ : .std.core.Nat) -> .std.core.Sym = s; k = ({ a = @{}; x = .@{ a }; { a = @{}; first a } }) 0; .@{ k }",
        ] {
            assert_eq!(
                sites(source, entry),
                sites(&format!("unused = 0; {source}"), entry)
            );
        }
    }
}

#[test]
fn result_position_blocks_keep_the_same_local_owner_path() {
    let site = |source: &str| {
        let mut path = None;
        let result = Compiler::new()
            .check_with(source.as_bytes(), None, |lookup, offer| {
                offer(match lookup {
                    Lookup::Local { site, .. } => {
                        assert!(path.replace(site.to_vec()).is_none());
                        b"selected"
                    }
                    Lookup::Read("selected") => b"7",
                    _ => panic!("{lookup:?}"),
                })?;
                Ok(())
            })
            .unwrap();
        assert_eq!(result.as_nat(), Some(7));
        path.unwrap()
    };
    let flat = "k = { u = 0; s = @{}; s }; .@{ k }";
    assert_eq!(site(flat), site("k = { u = 0; { s = @{}; s } }; .@{ k }"));
    assert_eq!(
        site(flat),
        site("k = { u = 0; ({ s = @{}; s } : .std.core.Sym) }; .@{ k }")
    );
    assert_eq!(
        site("k = { u = 0; @{ .std.core.TextSym \"s\" } = @{}; s }; .@{ k }"),
        site("k = { u = 0; { @{ .std.core.TextSym \"s\" } = @{}; s } }; .@{ k }")
    );
    let prefix = "first = \\ (a : .std.core.Sym) (_ : .std.core.Nat) -> .std.core.Sym = a;";
    let direct = site(&format!(
        "{prefix} k = first {{ s = @{{}}; s }} 0; .@{{ k }}"
    ));
    for wrapped in [
        format!("{prefix} k = ({{ first {{ s = @{{}}; s }} }}) 0; .@{{ k }}"),
        format!("{prefix} k = ({{ unused = 0; first {{ s = @{{}}; s }} }}) 0; .@{{ k }}"),
        format!(
            "{prefix} k = ((first {{ s = @{{}}; s }}) : .std.core.Nat -> .std.core.Sym) 0; .@{{ k }}"
        ),
    ] {
        assert_eq!(direct, site(&wrapped), "{wrapped}");
    }
    assert_eq!(
        site(&format!(
            "{prefix} k = ({{ s = @{{}}; first s }}) 0; .@{{ k }}"
        )),
        site(&format!(
            "{prefix} k = {{ s = @{{}}; first s 0 }}; .@{{ k }}"
        ))
    );
}

#[test]
fn field_owners_use_resolved_keys_and_generic_sites_do_not_multiply() {
    assert!(Compiler::new().check(b"k = @{}; k = @{}; k").is_err());
    let site = |source: &str| {
        let mut found = None;
        let result = Compiler::new()
            .check_with(source.as_bytes(), None, |lookup, offer| {
                let answer: &[u8] = match lookup {
                    Lookup::Local {
                        producer: None,
                        site,
                    } => {
                        assert!(found.replace(site.to_vec()).is_none());
                        b"selected"
                    }
                    Lookup::Read("selected") => b"7",
                    _ => panic!("{lookup:?}"),
                };
                offer(answer)?;
                Ok(())
            })
            .unwrap();
        assert_eq!(result.as_nat(), Some(7));
        found.unwrap()
    };
    let left = site("r = &{ left = { k = @{}; k }; right = { k = @{}; k }; }; .@{ r.left }");
    assert_eq!(
        site("k = { x = @{}; x }; .@{ k }"),
        site("k = { { x = @{}; x } }; .@{ k }")
    );
    assert_eq!(
        left,
        site("r = &{ right = { k = @{}; k }; left = { k = @{}; k }; }; .@{ r.left }")
    );
    assert_ne!(
        left,
        site("r = &{ left = { k = @{}; k }; right = { k = @{}; k }; }; .@{ r.right }")
    );
    assert_eq!(
        site("r = &{ @{ .std.core.TextSym \"left\" } = { k = @{}; k }; }; .@{ r.left }"),
        site(
            "name = .std.core.TextSym \"left\"; r = &{ @{ name } = { k = @{}; k }; }; .@{ r.left }"
        )
    );
    assert_ne!(
        site("key = @{}; r = &{ @{ key } = { k = @{}; k }; }; .@{ r.@{ key } }"),
        left
    );
    let result_site = ".@{ (&{ value = { k = @{}; k }; }).value }";
    assert_eq!(
        site(result_site),
        site(&format!("unused = 0; {result_site}"))
    );
    let generic = "get = \\ (_ : .std.core.Nat) -> .std.core.Sym = { k = @{}; k };";
    assert_eq!(
        site(&format!("{generic} .@{{ get 0 }}")),
        site(&format!("{generic} .@{{ get 1 }}"))
    );
    let generic_body = "\\ (K : .std.core.Sym) -> .std.core.Sym = { r = &{ token = { k = K; s = @{}; s }; }; r.token }";
    let generic_record = format!("get = {generic_body};");
    let duplicate = format!(
        "{generic_record} &{{ @{{ get (.std.core.TextSym \"a\") }} = 1; @{{ get (.std.core.TextSym \"b\") }} = 2; }}"
    );
    let error = Compiler::new().check(duplicate.as_bytes()).unwrap_err();
    assert!(error.message.contains("duplicate record key"), "{error:?}");
    let open_field = "get = \\ (K : .std.core.Sym) -> .std.core.Sym = { r = &{ @{ K } = { s = @{}; s }; }; r.@{ K } };";
    let duplicate = format!(
        "{open_field} &{{ @{{ get (.std.core.TextSym \"a\") }} = 1; @{{ get (.std.core.TextSym \"b\") }} = 2; }}"
    );
    let error = Compiler::new().check(duplicate.as_bytes()).unwrap_err();
    assert!(error.message.contains("duplicate record key"), "{error:?}");
    let distinct = format!(
        "{generic_record} get2 = {generic_body}; get_k = \\ (K : .std.core.Sym) -> .std.core.Sym = K; r = &{{ @{{ get_k (.std.core.TextSym \"a\") }} = 1; @{{ get_k (.std.core.TextSym \"b\") }} = 2; @{{ get (.std.core.TextSym \"a\") }} = 3; @{{ get2 (.std.core.TextSym \"a\") }} = 4; }}; r.@{{ get2 (.std.core.TextSym \"b\") }}"
    );
    assert_eq!(
        Compiler::new().check(distinct.as_bytes()).unwrap().as_nat(),
        Some(4)
    );
    let computed_field = r#"fixed = \ (_ : .std.core.Sym) -> .std.core.Sym = .std.core.TextSym "token"; get = \ (K : .std.core.Sym) -> .std.core.Sym = { r = &{ @{ fixed K } = { s = @{}; s }; }; r.token };"#;
    let duplicate = format!(
        r#"{computed_field} &{{ @{{ get (.std.core.TextSym "a") }} = 1; @{{ get (.std.core.TextSym "bcd") }} = 2; }}"#
    );
    let error = Compiler::new().check(duplicate.as_bytes()).unwrap_err();
    assert!(error.message.contains("duplicate record key"), "{error:?}");
    let grouped = "get = \\ (x : .std.core.Nat) (y : .std.core.Nat) (z : .std.core.Nat) -> .std.core.Sym = { k = @{}; k }; .@{ get 0 1 2 }";
    let nested = "get = \\ (x : .std.core.Nat) -> .std.core.Nat -> .std.core.Nat -> .std.core.Sym = \\ (y : .std.core.Nat) (z : .std.core.Nat) -> .std.core.Sym = { k = @{}; k }; .@{ get 0 1 2 }";
    let regrouped = "get = \\ (x : .std.core.Nat) (y : .std.core.Nat) -> .std.core.Nat -> .std.core.Sym = \\ (z : .std.core.Nat) -> .std.core.Sym = { k = @{}; k }; .@{ get 0 1 2 }";
    assert_eq!(site(grouped), site(nested));
    assert_eq!(site(grouped), site(regrouped));
    let block = "get = \\ (x : .std.core.Nat) -> .std.core.Nat -> .std.core.Nat -> .std.core.Sym = { k = @{}; \\ (y : .std.core.Nat) (z : .std.core.Nat) -> .std.core.Sym = k }; .@{ get 0 1 2 }";
    assert_ne!(site(grouped), site(block));
    let first = "first = \\ (a : .std.core.Sym) (_ : .std.core.Sym) -> .std.core.Sym = a;";
    let second = "second = \\ (_ : .std.core.Sym) (b : .std.core.Sym) -> .std.core.Sym = b;";
    let arguments = "{ k = @{}; k } { k = @{}; k }";
    assert_ne!(
        site(&format!("{first} .@{{ first {arguments} }}")),
        site(&format!("{second} .@{{ second {arguments} }}"))
    );
    let first_three = "first = \\ (a : .std.core.Sym) (_ : .std.core.Sym) (_ : .std.core.Sym) -> .std.core.Sym = a;";
    assert_eq!(
        site(&format!("{first} .@{{ first {arguments} }}")),
        site(&format!(
            "{first_three} .@{{ first {arguments} {{ k = @{{}}; k }} }}"
        ))
    );
    let arm = |value| {
        format!(
            "B = .std.core.Bool; x = B.{value}; .@{{ ^ x {{ False => {{ k = @{{}}; k }}; True => {{ k = @{{}}; k }}; }} }}"
        )
    };
    assert_ne!(site(&arm("False")), site(&arm("True")));
}

#[test]
fn inline_key_sites_stay_distinct_and_ignore_unrelated_text_fields() {
    let paths = |source: &str| {
        let mut sites = Vec::new();
        Compiler::new()
            .check_with(source.as_bytes(), None, |lookup, offer| {
                let answer: &[u8] = match lookup {
                    Lookup::Local {
                        producer: None,
                        site,
                    } => {
                        sites.push(site.to_vec());
                        b"selected"
                    }
                    Lookup::Read("selected") => b"7",
                    _ => panic!("{lookup:?}"),
                };
                offer(answer)?;
                Ok(())
            })
            .unwrap();
        sites
    };
    let inline = "@{ { a = @{}; a } } = { t = @{}; .@{ t } };";
    let one = paths(&format!("r = &{{ {inline} }}; r"));
    assert_eq!(one.len(), 1);
    assert_eq!(one, paths(&format!("r = &{{ other = 0; {inline} }}; r")));
    assert_eq!(
        one,
        paths(&format!(
            "r = &{{ @{{ .std.core.TextSym \"other\" }} = 0; {inline} }}; r"
        ))
    );
    let two = paths(&format!("r = &{{ {inline} {inline} }}; r"));
    assert_eq!(two.len(), 2);
    assert_ne!(two[0], two[1]);
    let separated = paths(&format!(
        "r = &{{ {inline} @{{ .std.core.TextSym \"other\" }} = 0; {inline} }}; r"
    ));
    assert_eq!(separated.len(), 2);
    assert_ne!(separated[0], separated[1]);
    let nested = paths(&format!(
        "r = &{{ left = &{{ {inline} }}; right = &{{ {inline} }}; }}; r"
    ));
    assert_eq!(nested.len(), 2);
    assert_ne!(nested[0], nested[1]);
}

#[test]
fn aliases_share_one_checked_unit_and_expose_real_cycles() {
    let compiler = Compiler::new();
    let mut requests = Vec::new();
    let checked = compiler
        .check_with(
            b"r = &{ @{ .a } = 7; }; _ = .a; r.@{ .b }",
            None,
            |query, offer| {
                requests.push(format!("{query:?}"));
                offer(match query {
                    Lookup::Text("a" | "b") => b"Left",
                    Lookup::Read("Left") => b"k = @{}; k",
                    _ => panic!("{query:?}"),
                })?;
                Ok(())
            },
        )
        .unwrap();
    assert_eq!(checked.as_nat(), Some(7));
    assert_eq!(
        requests,
        [r#"Text("a")"#, r#"Read("Left")"#, r#"Text("b")"#]
    );

    let e = compiler
        .check_with(b".a", None, |query, offer| {
            offer(match query {
                Lookup::Text("a" | "alias") => b"Left",
                Lookup::Read("Left") => b".b",
                Lookup::Text("b") => b"Right",
                Lookup::Read("Right") => b"_ = .alias; 1",
                _ => panic!("{query:?}"),
            })?;
            Ok(())
        })
        .unwrap_err();
    assert_eq!(e.kind, ErrorKind::DependencyCycle);
    assert_eq!(e.unit.as_deref(), Some("Right"));
    assert_eq!(e.span, 5..10);
    assert!(e.message.contains("Left -> Right -> Left"));
}

#[test]
fn only_a_complete_read_supplies_source() {
    let c = Compiler::new();
    for (chunk, end, kind) in [
        (None, Err(ProviderError::Missing), ErrorKind::ProviderFailed),
        (None, Err(ProviderError::Failed), ErrorKind::ProviderFailed),
        (
            Some(&b"42"[..]),
            Err(ProviderError::Failed),
            ErrorKind::ProviderFailed,
        ),
        (Some(&b"42\xff"[..]), Ok(()), ErrorKind::Invalid),
    ] {
        let e = c
            .check_with(b"&{ id = .id; }", Some("api"), |query, offer| match query {
                Lookup::Text("id") => {
                    offer(b"value")?;
                    Ok(())
                }
                Lookup::Read("value") => {
                    if let Some(data) = chunk {
                        offer(data)?;
                    }
                    end
                }
                _ => panic!("{query:?}"),
            })
            .unwrap_err();
        assert_eq!(e.kind, kind);
        if kind == ErrorKind::Invalid {
            assert_eq!(e.unit.as_deref(), Some("value"));
            assert_eq!(e.span, 2..3);
        } else {
            assert_eq!(e.unit.as_deref(), Some("api"));
            assert_eq!(e.span, 9..11);
        }
    }
    for number in [42, 7] {
        let result = c
            .check_with(b"&{ id = .id; }.id", Some("api"), |query, offer| {
                match query {
                    Lookup::Text("id") => offer(b"value")?,
                    Lookup::Read("value") => offer(number.to_string().as_bytes())?,
                    _ => panic!("{query:?}"),
                }
                Ok(())
            })
            .unwrap();
        assert_eq!(result.as_nat(), Some(number));
    }
}

#[test]
fn limits_apply_to_the_assembled_row() {
    let mut compiler = Compiler::new();
    compiler.limits.source_bytes = 4;
    let e = compiler
        .check_with(b".a", None, |query, offer| {
            match query {
                Lookup::Text("a") => offer(b"row")?,
                Lookup::Read("row") => {
                    offer(b"1234")?;
                    assert_eq!(offer(b"5"), Err(ProviderError::Failed));
                }
                _ => panic!("{query:?}"),
            }
            Ok(())
        })
        .unwrap_err();
    assert_eq!(e.kind, ErrorKind::Limit);
}

#[test]
fn selection_is_separate_from_builtin_keys_and_from_reading_bytes() {
    let mut c = Compiler::new();
    assert!(Compiler::new().add_unit(&"x".repeat(4096), b"0").is_ok());
    assert_eq!(
        c.add_unit("", b"0").unwrap_err().kind,
        ErrorKind::Unsupported
    );
    assert_eq!(
        c.add_unit(&"x".repeat(4097), b"0").unwrap_err().kind,
        ErrorKind::Unsupported
    );
    let entry = br#"_ = .std.core.Nat; .@{ .std.core.BytesSym b"std" }"#;
    let checked = c
        .check_with(entry, None, |lookup, offer| {
            offer(match lookup {
                Lookup::Bytes(b"std") => b"std",
                Lookup::Read("std") => b"42",
                _ => panic!("{lookup:?}"),
            })?;
            Ok(())
        })
        .unwrap();
    assert_eq!(checked.as_nat(), Some(42));
    let mut calls = 0;
    let e = c
        .check_with(b".x", None, |_, _| {
            calls += 1;
            Err(ProviderError::Missing)
        })
        .unwrap_err();
    assert_eq!(e.kind, ErrorKind::InputMissing);
    assert_eq!(calls, 1);
    for bytes in [&b""[..], b"\xff", b"x"] {
        let e = c
            .check_with(b".x", None, |query, offer| {
                assert_eq!(query, Lookup::Text("x"));
                offer(bytes)?;
                if bytes == b"x" {
                    Err(ProviderError::Missing)
                } else {
                    Ok(())
                }
            })
            .unwrap_err();
        assert_eq!(e.kind, ErrorKind::ProviderFailed);
    }
    c.add_unit("x", b"1").unwrap();
    assert!(c.check_with(b".x", None, |_, _| panic!()).is_err());
}

#[test]
fn a_cycle_reuses_the_selection_before_the_unit_is_complete() {
    let mut c = Compiler::new();
    c.limits.resolver_bytes = 3;
    let mut calls = 0;
    let e = c
        .check_with(b".x", None, |query, offer| {
            calls += 1;
            offer(match query {
                Lookup::Text("x") => b"X",
                Lookup::Read("X") => b".x",
                _ => panic!("{query:?}"),
            })?;
            Ok(())
        })
        .unwrap_err();
    assert_eq!(calls, 2);
    assert_eq!(e.kind, ErrorKind::DependencyCycle);
    assert!(e.message.contains("X -> X"));
}

#[test]
fn a_named_entry_is_already_on_the_dependency_path() {
    let c = Compiler::new();
    let e = c
        .check_with(b".b", Some("A"), |query, offer| {
            offer(match query {
                Lookup::Text("b") => b"B",
                Lookup::Read("B") => b".again",
                Lookup::Text("again") => b"A",
                _ => panic!("{query:?}"),
            })?;
            Ok(())
        })
        .unwrap_err();
    assert_eq!(e.unit.as_deref(), Some("B"));
    assert!(e.message.contains("A -> B -> A"));
    let e = c
        .check_with(b"k = @{}; .@{ k }", Some("A"), |query, offer| {
            assert!(
                matches!(query, Lookup::Local { producer: Some("A"), site } if !site.is_empty())
            );
            offer(b"A")?;
            Ok(())
        })
        .unwrap_err();
    assert!(e.message.contains("A -> A"));
}

#[test]
fn empty_inputs_and_total_byte_budget() {
    let mut c = Compiler::new();
    let provider = |query: Lookup<'_>, offer: &mut dyn FnMut(&[u8]) -> sigmal::ProviderResult| {
        match query {
            Lookup::Local {
                producer: None,
                site,
            } if !site.is_empty() => offer(b"empty")?,
            Lookup::Read("empty") => offer(b"")?,
            _ => panic!("{query:?}"),
        }
        Ok(())
    };
    let source = b"k = @{}; x : .std.core.Unit = .@{ k }; x";
    c.limits.resolver_bytes = 5;
    c.check_with(source, None, provider).unwrap();
    c.limits.resolver_bytes = 4;
    assert_eq!(
        c.check_with(source, None, provider).unwrap_err().kind,
        ErrorKind::Limit
    );
}

#[test]
fn a_retry_with_an_inferred_motive_keeps_the_resolver_diagnostic() {
    let source = r"N = .std.core.Nat;
        T = #{ Base; Loop(x : T); };
        P = \ (t : T) -> $ { 0 } = ^ t { Base => N; Loop _ => N; };
        step = \ (t : T) (_ : P t) -> P (T.Loop t) = 1;
        f = \ (t : T) -> P t = ^ t {
            Base => 0;
            Loop x => { _ = .alias; step x (f x) };
        };
        f (T.Loop T.Base)";
    let local = source
        .replace("Base => 0;", "Base => { k = @{}; _ = .@{ k }; 0 };")
        .replace("_ = .alias;", "");
    let mut calls = 0;
    let value = Compiler::new()
        .check_with(local.as_bytes(), Some("Entry"), |query, offer| {
            calls += 1;
            match query {
                Lookup::Local {
                    producer: Some("Entry"),
                    site,
                } if !site.is_empty() => offer(b"K"),
                Lookup::Read("K") => offer(b"42"),
                _ => panic!("{query:?}"),
            }
        })
        .unwrap();
    assert_eq!(calls, 2);
    assert_eq!(value.as_nat(), Some(1));

    let mut calls = 0;
    let bad = Compiler::new()
        .check_with(source.as_bytes(), Some("Entry"), |q, offer| {
            calls += 1;
            match q {
                Lookup::Text("alias") => offer(b"Broken"),
                Lookup::Read("Broken") => offer(b"42\xff"),
                _ => panic!("{q:?}"),
            }
        })
        .unwrap_err();
    assert_eq!(calls, 2);
    assert_eq!(bad.unit.as_deref(), Some("Broken"));
    assert_eq!(bad.span, 2..3);

    for kind in [
        ErrorKind::DependencyCycle,
        ErrorKind::ProviderFailed,
        ErrorKind::InputMissing,
    ] {
        let mut calls = 0;
        let e = Compiler::new()
            .check_with(source.as_bytes(), Some("Entry"), |q, offer| {
                calls += 1;
                assert_eq!(q, Lookup::Text("alias"));
                match kind {
                    ErrorKind::DependencyCycle => offer(b"Entry"),
                    ErrorKind::ProviderFailed => Err(ProviderError::Failed),
                    _ => Err(ProviderError::Missing),
                }
            })
            .unwrap_err();
        assert_eq!(calls, 1);
        assert_eq!(e.kind, kind);
        assert_eq!(e.unit.as_deref(), Some("Entry"));
        assert_eq!(&source[e.span], "alias");
        if kind == ErrorKind::DependencyCycle {
            assert!(e.message.contains("Entry -> Entry"));
        }
    }
}

#[test]
fn the_entry_name_does_not_consume_a_dependency_slot() {
    for entry in [None, Some("Entry")] {
        for count in [16, 17] {
            let result = Compiler::new().check_with(b".k0", entry, |query, offer| match query {
                Lookup::Text(key) => offer(key.as_bytes()),
                Lookup::Read(id) => {
                    let next = id[1..].parse::<usize>().unwrap() + 1;
                    if next == count {
                        offer(b"42")
                    } else {
                        offer(format!(".k{next}").as_bytes())
                    }
                }
                _ => panic!("{query:?}"),
            });
            if count == 16 {
                assert_eq!(result.unwrap().as_nat(), Some(42));
            } else {
                let error = result.unwrap_err();
                assert_eq!(error.kind, ErrorKind::Limit);
                assert!(error.message.contains("unit nesting"));
            }
        }
    }
}

#[test]
fn chunk_size_does_not_choose_which_limit_failed() {
    for (budget, kind) in [(4095, ErrorKind::Limit), (4096, ErrorKind::ProviderFailed)] {
        let mut c = Compiler::new();
        c.limits.resolver_bytes = budget;
        for size in [1, 4097] {
            let error = c
                .check_with(b".k", None, |_, offer| {
                    for chunk in [b'x'; 4097].chunks(size) {
                        offer(chunk)?;
                    }
                    Ok(())
                })
                .unwrap_err();
            assert_eq!(error.kind, kind);
        }
    }
}

#[test]
fn private_numeric_inputs_never_shadow_the_hosts_units() {
    let entry = b"_ = .naturals; _ = .std; _ = .arithmetic; x : .std.core.Nat = .naturals; x";
    let checked = Compiler::new()
        .check_with(entry, None, |query, offer| match query {
            Lookup::Text("naturals" | "arithmetic") => offer(b"n"),
            Lookup::Read("n") => offer(b"42"),
            _ => panic!("{query:?}"),
        })
        .unwrap();
    assert_eq!(checked.as_nat(), Some(42));
}

#[test]
fn a_natural_key_keeps_all_its_bytes_and_its_constructor() {
    let input = br"&{ Nat; NatSym; } = .std.core.prelude;
        n = 340282366920938463463374607431768211455;
        _ = .@{ NatSym n };
        _ = .@{ NatSym (Nat.S n) };
        .@{ NatSym 0x1_0000_0000_0000_0000_0000_0000_0000_0000 }";
    let mut keys = 0;
    let result = Compiler::new()
        .check_with(input, None, |query, offer| match query {
            Lookup::Nat(u128::MAX) => {
                keys += 1;
                offer(b"last")
            }
            Lookup::WideNat(bytes) => {
                assert_eq!(bytes, [vec![0; 16], vec![1]].concat());
                keys += 1;
                offer(b"next")
            }
            Lookup::Read("last") => offer(b"7"),
            Lookup::Read("next") => offer(b"42"),
            _ => panic!("{query:?}"),
        })
        .unwrap();
    assert_eq!(keys, 2);
    assert_eq!(result.as_nat(), Some(42));
}
