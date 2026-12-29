// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind, Lookup, ProviderError};

#[test]
fn raw_units_are_byte_values_even_when_the_bytes_are_not_source() {
    let mut compiler = Compiler::new();
    compiler
        .add_raw_unit("raw", b"\xff\0\"".as_slice())
        .unwrap();
    compiler.add_raw_unit("empty", b"".as_slice()).unwrap();
    compiler.add_unit("source", b"42").unwrap();
    let proof = br#"&{ ByteString; bytes; } = .std.core;
        Eq = \ (A : $ { 0 }) (x : A) (y : A) -> $ { 0 } = #{ Refl : Eq A x x; };
        witness : Eq ByteString (.raw) b"\xff\0\"" = Eq.Refl ByteString (.raw);
        bytes.length (.raw)"#;
    assert_eq!(compiler.check(proof).unwrap().as_nat(), Some(3));
    assert_eq!(
        compiler
            .check(b".std.core.bytes.length (.empty)")
            .unwrap()
            .as_nat(),
        Some(0)
    );
    assert_eq!(compiler.check(b".source").unwrap().as_nat(), Some(42));

    let mut source = Compiler::new();
    source.add_unit("raw", b"\xff").unwrap();
    assert_eq!(source.check(b".raw").unwrap_err().kind, ErrorKind::Invalid);
    assert!(source.add_raw_unit("raw", b"\xff".as_slice()).is_err());
}

#[test]
fn a_resolver_alias_uses_registered_raw_bytes_without_reading_source() {
    let mut compiler = Compiler::new();
    compiler.add_raw_unit("stored", b"42".as_slice()).unwrap();
    assert_eq!(
        compiler
            .check_with(b".std.core.bytes.length (.stored)", None, |_, _| {
                panic!("a registered raw ID takes precedence over source lookup")
            })
            .unwrap()
            .as_nat(),
        Some(2)
    );
    let checked = compiler
        .check_with(
            b".std.core.bytes.length (.asset)",
            None,
            |lookup, offer| match lookup {
                Lookup::Text("asset") => offer(b"stored"),
                Lookup::Read(_) => panic!("raw bytes must not be parsed as source"),
                _ => Err(ProviderError::Missing),
            },
        )
        .unwrap();
    assert_eq!(checked.as_nat(), Some(2));
}

#[test]
fn raw_units_obey_the_in_memory_resolver_limit() {
    let mut compiler = Compiler::new();
    compiler.limits.resolver_bytes = 2;
    assert_eq!(
        compiler
            .add_raw_unit("large", b"abc".as_slice())
            .unwrap_err()
            .kind,
        ErrorKind::Limit
    );

    compiler.limits.resolver_bytes = 3;
    compiler.add_raw_unit("a", b"ab".as_slice()).unwrap();
    compiler.add_raw_unit("b", b"cd".as_slice()).unwrap();
    assert_eq!(
        compiler.check(b"&{ a = .a; b = .b; }").unwrap_err().kind,
        ErrorKind::Limit
    );
}

#[test]
fn changing_raw_bytes_invalidates_a_saved_import_interface() {
    let source = b".std.core.bytes.length (.raw)";
    let mut original = Compiler::new();
    original.add_raw_unit("raw", b"ab".as_slice()).unwrap();
    let saved = original.check(source).unwrap().into_interface().unwrap();

    let mut changed = Compiler::new();
    changed.add_raw_unit("raw", b"abc".as_slice()).unwrap();
    changed.add_unit("consumer", source).unwrap();
    changed.add_interface("consumer", saved).unwrap();
    assert_eq!(
        changed.check(b".consumer").unwrap_err().kind,
        ErrorKind::Invalid
    );
}
