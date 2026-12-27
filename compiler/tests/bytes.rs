// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind, Export, Target};

#[test]
fn bytes_are_unsigned_and_widen_only_on_request() {
    let c = Compiler::new();
    let check = |expr: &str| c.check(format!("&{{ ... }} = .machine; {expr}").as_bytes());
    for n in 0..=u8::MAX {
        let b = check(&format!("b : U8 = {n}; b")).unwrap();
        assert_eq!(b.as_u8(), Some(n));
        assert_eq!(b.as_u32(), None);
        let word = check(&format!("widen {n}.0")).unwrap();
        assert_eq!(word.as_u32(), Some(u32::from(n)));
    }
    for (expr, n) in [
        ("b : U8 = 255; widen b", 255),
        (r"(\ (b : U8) -> U32 = widen b) 255", 255),
        ("widen (^ eqWord 0 0 { False => 1; True => 2; })", 2),
    ] {
        assert_eq!(check(expr).unwrap().as_u32(), Some(n));
    }
    for (source, reason) in [
        ("b : U8 = 256; b", "exceeds U8"),
        ("widen 256", "exceeds U8"),
        ("widen 2.5", "fractional"),
        ("b : U8 = 0; wrapAdd b 0", "expected type"),
        ("w : U32 = 0; widen w", "expected type"),
        ("widen b\"a\"", "expected type"),
    ] {
        let error = check(source).unwrap_err();
        assert_eq!(error.kind, ErrorKind::Invalid);
        assert!(error.message.contains(reason), "{error}");
    }
    for (expr, arity) in [
        ("b : U8 = 200; b", 0),
        (r"\ (b : U8) -> U32 = widen b", 1),
        (
            r"\ (n : U32) -> U8 = ^ eqWord n 0 { False => 128; True => 255; }",
            1,
        ),
    ] {
        let unit = check(expr).unwrap();
        assert_eq!(
            unit.llvm_ir("wrong", arity).unwrap_err().kind,
            ErrorKind::Unsupported
        );
    }
}

#[test]
fn widen_after_a_runtime_choice() {
    let source = br"&{ ... } = .machine;
        choose = \ (x : U32) -> U8 = ^ eqWord x 0 { False => 128; True => 255; };
        \ (n : U32) -> U32 = widen (choose n)";
    let input = Compiler::new().check(source).unwrap();
    let ir = input.llvm_ir("pick", 1).unwrap();
    assert!(ir.contains("select i1") && ir.contains("i8 255, i8 128"));
    assert!(ir.contains("zext i8"));
}

const CHECKSUM: &str = include_str!("../../book/src/examples/checksum.sigmal");
const INPUTS: &[u8] = include_bytes!("../../book/src/examples/checksum-inputs.sigmal");
const LIST_FOLD: &str = include_str!("../../book/src/examples/list-byte-fold.sigmal");
const LIST_WORDS: &str = include_str!("../../book/src/examples/list-byte-fold-words.sigmal");
const LIST_RECORD: &str = include_str!("../../book/src/examples/list-byte-record-fold.sigmal");
const LIST_RIGHT: &str = include_str!("../../book/src/examples/list-byte-right-fold.sigmal");
const LIST_ESCAPE: &str = include_str!("../../book/src/examples/list-byte-escape.sigmal");
const LIST_IDENTITY: &str = include_str!("../../book/src/examples/list-byte-identity.sigmal");
const LIST_TIDY: &str = include_str!("../../book/src/examples/list-byte-tidy.sigmal");
const LIST_STATE_FOLD: &str = include_str!("../../book/src/examples/list-byte-state-fold.sigmal");
const LIST_KEYED: &str = include_str!("../../book/src/examples/list-byte-keyed.sigmal");
const STRING_KEYED: &str = include_str!("../../book/src/examples/runtime-byte-string-keyed.sigmal");
const LIST_FIVE: &str = include_str!("../../book/src/examples/list-byte-five-words.sigmal");

#[test]
fn caller_words_control_a_buffered_list_producer() {
    let compiler = Compiler::new();
    let list = compiler.check(LIST_KEYED.as_bytes()).unwrap();
    let string = compiler.check(STRING_KEYED.as_bytes()).unwrap();
    let five = compiler.check(LIST_FIVE.as_bytes()).unwrap();
    for target in [Target::X86_64, Target::Wasm32, Target::WindowsX86_64] {
        let list_ir = Export::new("keyed", 2).list_ir(&list, target).unwrap();
        assert!(list_ir.contains("i32 %arg0, i32 %arg1, ptr %output"));
        assert_eq!(
            list_ir,
            Export::new("keyed", 2).list_ir(&string, target).unwrap()
        );
        let five_ir = Export::new("five", 5).list_ir(&five, target).unwrap();
        assert!(five_ir.contains("i32 %arg4, ptr %output"));
    }
    for arity in [1, 3] {
        assert_eq!(
            Export::new("bad", arity)
                .list_ir(&list, Target::X86_64)
                .unwrap_err()
                .kind,
            ErrorKind::Unsupported
        );
    }
    assert_eq!(
        Export::new("bad", 60).validate_list().unwrap_err().kind,
        ErrorKind::Unsupported
    );

    let binders = (0..59)
        .map(|i| format!(" (_word{i} : U32)"))
        .collect::<String>();
    let source = format!(
        r"&{{ List; }} = .std.core; &{{ U8; U32; }} = .machine; \ (xs : List U8){binders} -> List U8 = xs"
    );
    let many = compiler.check(source.as_bytes()).unwrap();
    let ir = Export::new("many", 59)
        .list_ir(&many, Target::X86_64)
        .unwrap();
    assert!(ir.contains("i32 %arg58, ptr %output"));

    let wrong_word = compiler
        .check(
            br"&{ List; Nat; } = .std.core; &{ U8; } = .machine;
               \ (xs : List U8) (_n : Nat) -> List U8 = xs",
        )
        .unwrap();
    assert!(
        Export::new("wrong", 1)
            .list_ir(&wrong_word, Target::X86_64)
            .is_err()
    );
    let two_states = compiler
        .check(
            br"&{ List; } = .std.core; &{ U8; U32; lowByte; } = .machine;
               go = \ (xs : List U8) (a : U32) (b : U32) -> List U8 = ^ xs {
                   Nil => List.Cons U8 (lowByte b) (List.Nil U8);
                   Cons x tail => List.Cons U8 (lowByte a) (go tail a b);
               }; go",
        )
        .unwrap();
    assert_eq!(
        Export::new("twoStates", 2)
            .list_ir(&two_states, Target::X86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
}

#[test]
fn a_runtime_byte_string_uses_the_checked_word_view() {
    let c = Compiler::new();
    let fold_source = include_str!("../../book/src/examples/runtime-byte-string-fold.sigmal");
    let copy_source = include_str!("../../book/src/examples/runtime-byte-string-copy.sigmal");
    let escape_source = include_str!("../../book/src/examples/runtime-byte-string-escape.sigmal");
    let sum = c.check(fold_source.as_bytes()).unwrap();
    let copy = c.check(copy_source.as_bytes()).unwrap();
    let escape = c.check(escape_source.as_bytes()).unwrap();
    let list_sum = c
        .check(
            fold_source
                .replace("s : ByteString", "s : .std.core.List U8")
                .replace("bytes.toList s", "s")
                .as_bytes(),
        )
        .unwrap();
    let list_copy = c
        .check(
            copy_source
                .replace("s : ByteString", "s : List U8")
                .replace("bytes.toList s", "s")
                .as_bytes(),
        )
        .unwrap();
    let list_escape = c
        .check(
            escape_source
                .replace("s : ByteString", "s : List U8")
                .replace("bytes.toList s", "s")
                .as_bytes(),
        )
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32, Target::WindowsX86_64] {
        assert_eq!(
            sum.byte_fold_ir("sumString", target).unwrap(),
            list_sum.byte_fold_ir("sumString", target).unwrap()
        );
        assert_eq!(
            copy.list_ir("copyString", target).unwrap(),
            list_copy.list_ir("copyString", target).unwrap()
        );
        assert_eq!(
            escape.list_ir("escapeString", target).unwrap(),
            list_escape.list_ir("escapeString", target).unwrap()
        );
    }
    for bad in [
        fold_source.replace("bytes.toList s", ".std.core.List.Nil U8"),
        fold_source.replace(
            "step 0 (",
            "step (^ bytes.length s { Zero => 1; S _ => 2; }) (",
        ),
        copy_source.replace("bytes.toList s", "List.Nil U8"),
        String::from(
            r"&{ ByteString; Fin; List; } = .std.core;
            &{ U8; } = .machine;
            bad = \ (xs : List (Fin 256)) -> List U8 = ^ xs {
                Nil => List.Nil U8;
                Cons x tail => List.Cons U8 0 (bad tail);
            };
            \ (s : ByteString) -> List U8 = bad s.octets",
        ),
    ] {
        let checked = c.check(bad.as_bytes()).unwrap();
        let error = if bad.contains("list.foldLeft U8 U32") {
            checked.byte_fold_ir("bad", Target::X86_64).unwrap_err()
        } else {
            checked.list_ir("bad", Target::X86_64).unwrap_err()
        };
        assert_eq!(error.kind, ErrorKind::Unsupported);
    }
}

#[test]
fn a_portable_byte_string_export_rebuilds_the_standard_word_view() {
    let source = include_bytes!("../../book/src/examples/runtime-byte-string-copy.sigmal");
    let package = Compiler::new()
        .check(source)
        .unwrap()
        .into_proof_package()
        .unwrap();
    let mut fresh = Compiler::new();
    fresh.add_portable_package("copy", package).unwrap();
    let checked = fresh.check(b".copy").unwrap();
    assert!(checked.list_ir("copyString", Target::X86_64).is_ok());

    let fold = include_bytes!("../../book/src/examples/runtime-byte-string-fold.sigmal");
    let package = Compiler::new()
        .check(fold)
        .unwrap()
        .into_proof_package()
        .unwrap();
    let mut fresh = Compiler::new();
    fresh.add_portable_package("fold", package).unwrap();
    let checked = fresh.check(b".fold").unwrap();
    assert!(checked.byte_fold_ir("sumString", Target::Wasm32).is_ok());
}

#[test]
fn a_rebuilt_nominal_domain_still_uses_the_byte_string_view() {
    let source = br"&{ ByteString; bytes; List; Fin; } = .std.core;
        &{ U8; } = .machine;
        like = \ (A : $ { 0 }) (_ : A) (f : A -> List U8) -> (A -> List U8) = f;
        like _ (ByteString.Wrap (&{ octets = List.Nil (Fin 256); })) bytes.toList";
    let checked = Compiler::new().check(source).unwrap();
    assert!(checked.list_ir("copyString", Target::X86_64).is_ok());
}

#[test]
fn a_pure_byte_list_producer_has_a_buffered_export() {
    let unit = Compiler::new().check(LIST_ESCAPE.as_bytes()).unwrap();
    let identity = Compiler::new().check(LIST_IDENTITY.as_bytes()).unwrap();
    let alias = Compiler::new()
        .check(
            br"&{ List; } = .std.core; &{ U8; } = .machine;
            copy = \ (xs : List U8) -> List U8 = xs;
            copy",
        )
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32, Target::WindowsX86_64] {
        let ir = unit.list_ir("escape", target).unwrap();
        assert!(ir.contains("%short = icmp ugt"));
        assert!(ir.contains("store i8"));
        assert!(ir.contains("ret i32 3"));
        let ir = identity.list_ir("copyBytes", target).unwrap();
        assert!(ir.contains("%short = icmp ugt"));
        assert!(ir.contains("store i8"));
        assert_eq!(ir, alias.list_ir("copyBytes", target).unwrap());
    }
    for source in [
        r"&{ List; } = .std.core; &{ U8; } = .machine;
           \ (xs : List U8) -> List U8 = ^ xs {
               Nil => List.Nil U8;
               Cons byte tail => tail;
           }",
        r"&{ List; } = .std.core; &{ U8; } = .machine;
           \ (xs : List U8) -> List U8 = List.Cons U8 0 xs",
    ] {
        let checked = Compiler::new().check(source.as_bytes()).unwrap();
        assert_eq!(
            checked
                .list_ir("rejected", Target::X86_64)
                .unwrap_err()
                .kind,
            ErrorKind::Unsupported
        );
    }
}

#[test]
fn a_byte_list_producer_can_thread_one_u32_state() {
    let unit = Compiler::new().check(LIST_TIDY.as_bytes()).unwrap();
    for target in [Target::X86_64, Target::Wasm32, Target::WindowsX86_64] {
        let ir = unit.list_ir("tidy", target).unwrap();
        assert!(ir.contains("%count_state = phi i32"));
        assert!(ir.contains("%write_state = phi i32"));
    }
    for source in [
        r"&{ List; } = .std.core; &{ U8; U32; widen; } = .machine;
           bad = \ (xs : List U8) (last : U32) -> List U8 = ^ xs {
               Nil => List.Nil U8;
               Cons byte tail => List.Cons U8 byte
                   (bad tail (widen (^ tail { Nil => 0; Cons next rest => next; })));
           };
           \ (xs : List U8) -> List U8 = bad xs 0",
        r"&{ List; } = .std.core; &{ U8; } = .machine;
           reverse = \ (xs : List U8) (acc : List U8) -> List U8 = ^ xs {
               Nil => acc;
               Cons byte tail => reverse tail (List.Cons U8 byte acc);
           };
           \ (xs : List U8) -> List U8 = reverse xs (List.Nil U8)",
    ] {
        let checked = Compiler::new().check(source.as_bytes()).unwrap();
        assert_eq!(
            checked
                .list_ir("rejected", Target::X86_64)
                .unwrap_err()
                .kind,
            ErrorKind::Unsupported
        );
    }
}

#[test]
fn a_state_step_and_suffix_can_run_checked_nat_folds() {
    let unit = Compiler::new().check(LIST_STATE_FOLD.as_bytes()).unwrap();
    for target in [Target::X86_64, Target::Wasm32, Target::WindowsX86_64] {
        let ir = unit.list_ir("mix", target).unwrap();
        assert!(ir.contains("%count_body_state = phi i32"));
        assert!(ir.contains("%write_body_state = phi i32"));
        assert!(ir.contains("nat_test"));
    }
}

#[test]
fn shared_byte_list_choices_obey_the_emission_budget() {
    let mut source = String::from(
        r"&{ List; } = .std.core; &{ U8; U32; eqWord; widen; } = .machine;
        emit = \ (xs : List U8) -> List U8 = ^ xs {
            Nil => List.Nil U8;
            Cons byte tail => {
                a0 = emit tail;",
    );
    for i in 1..=14 {
        source.push_str(&format!(
            "a{i} = ^ eqWord (widen byte) {i} {{ True => List.Cons U8 byte a{}; False => a{}; }};",
            i - 1,
            i - 1
        ));
    }
    source.push_str("a14 }; }; emit");
    let unit = Compiler::new().check(source.as_bytes()).unwrap();
    assert_eq!(
        unit.list_ir("expanding", Target::Wasm32).unwrap_err().kind,
        ErrorKind::Limit
    );
}

fn fixture() -> Compiler {
    let mut c = Compiler::new();
    c.add_unit("checksumInputs", INPUTS).unwrap();
    c
}

#[test]
fn a_pure_standard_list_of_bytes_uses_the_checked_forward_fold() {
    let compiler = Compiler::new();
    let list = compiler.check(LIST_FOLD.as_bytes()).unwrap();
    let bytes = compiler
        .check(
            br"&{ Bytes; M; U8; U32; foldBytes; wrapAdd; widen; } = .machine;
            step = \ (acc : U32) (byte : U8) -> U32 =
                wrapAdd (wrapAdd acc acc) (widen byte);
            \ (input : Bytes) -> M U32 = foldBytes step 1 input",
        )
        .unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        let ir = list.byte_fold_ir("checksum", target).unwrap();
        assert_eq!(ir, bytes.byte_fold_ir("checksum", target).unwrap());
        assert_eq!(ir.matches("load i8").count(), 1);
        assert!(ir.contains("%acc = phi i32 [ 1, %entry ]"));
    }
    assert_eq!(
        Export::new("checksum", 1)
            .byte_fold_ir(&list, Target::X86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
    let wrong_element = compiler
        .check(
            br"&{ List; } = .std.core; &{ I8; U32; } = .machine;
            \ (input : List I8) -> U32 = 1",
        )
        .unwrap();
    assert_eq!(
        wrong_element
            .byte_fold_ir("checksum", Target::X86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );

    let unrelated = LIST_FOLD.replace(
        "list.foldLeft U8 U32 step 1 input",
        "list.foldLeft U8 U32 step 1 (List.Nil U8)",
    );
    assert_eq!(
        compiler
            .check(unrelated.as_bytes())
            .unwrap()
            .byte_fold_ir("checksum", Target::X86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
    let other_subject = r"&{ List; list; } = .std.core;
        &{ U8; U32; wrapAdd; widen; } = .machine;
        step = \ (acc : U32) (byte : U8) -> U32 = wrapAdd acc (widen byte);
        rest = \ (xs : List U8) -> List U8 = ^ xs {
            Nil => List.Nil U8;
            Cons x tail => tail;
        };
        \ (input : List U8) -> U32 = list.foldLeft U8 U32 step 1 (rest input)";
    assert_eq!(
        compiler
            .check(other_subject.as_bytes())
            .unwrap()
            .byte_fold_ir("checksum", Target::X86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
    let changed_nil = r"&{ List; } = .std.core;
        &{ U8; U32; wrapAdd; widen; } = .machine;
        step = \ (acc : U32) (byte : U8) -> U32 = wrapAdd acc (widen byte);
        from = \ (xs : List U8) -> U32 -> U32 = ^ xs {
            Nil => \ (acc : U32) -> U32 = wrapAdd acc 1;
            Cons x tail => \ (acc : U32) -> U32 = from tail (step acc x);
        };
        \ (xs : List U8) -> U32 = from xs 1";
    assert_eq!(
        compiler
            .check(changed_nil.as_bytes())
            .unwrap()
            .byte_fold_ir("checksum", Target::X86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
    for source in [
        r"&{ U8; U32; wrapAdd; widen; } = .machine;
          Copy = \ (A : $ { 0 }) -> $ { 0 } = #@{} {
              Nil;
              Cons(x : A)(tail : Copy A);
          };
          step = \ (acc : U32) (byte : U8) -> U32 = wrapAdd acc (widen byte);
          from = \ (xs : Copy U8) -> U32 -> U32 = ^ xs {
              Nil => \ (acc : U32) -> U32 = acc;
              Cons x tail => \ (acc : U32) -> U32 = from tail (step acc x);
          };
          \ (input : Copy U8) -> U32 = from input 1",
        r"&{ List; } = .std.core;
          &{ U8; U32; eqWord; wrapAdd; widen; } = .machine;
          step = \ (acc : U32) (byte : U8) -> U32 = wrapAdd acc (widen byte);
          from = \ (xs : List U8) -> U32 -> U32 = ^ xs {
              Nil => \ (acc : U32) -> U32 = acc;
              Cons x tail => \ (acc : U32) -> U32 = ^ eqWord (widen x) 0 {
                  True => acc;
                  False => from tail (step acc x);
              };
          };
          \ (input : List U8) -> U32 = from input 1",
        r"&{ List; } = .std.core;
          &{ U8; U32; wrapAdd; widen; } = .machine;
          step = \ (acc : U32) (byte : U8) -> U32 = wrapAdd acc (widen byte);
          from = \ (xs : List U8) -> U32 -> U32 = ^ xs {
              Nil => \ (acc : U32) -> U32 = acc;
              Cons x tail => \ (acc : U32) -> U32 =
                  from tail (from tail (step acc x));
          };
          \ (input : List U8) -> U32 = from input 1",
    ] {
        let checked = compiler.check(source.as_bytes()).unwrap();
        assert_eq!(
            checked
                .byte_fold_ir("checksum", Target::X86_64)
                .unwrap_err()
                .kind,
            ErrorKind::Unsupported,
            "{source}"
        );
    }
}

#[test]
fn a_pure_byte_list_right_fold_reads_bytes_from_the_end() {
    let compiler = Compiler::new();
    let unit = compiler.check(LIST_RIGHT.as_bytes()).unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        let ir = unit.byte_fold_ir("listRight", target).unwrap();
        assert!(ir.contains("%reverse_i = sub"));
        assert!(ir.contains("icmp ugt"));
        assert!(ir.contains("mul i32 %acc, 33"));
    }
    let examines_tail = LIST_RIGHT.replace(
        "wrapAdd (wrapMul (right tail) 33) (widen byte)",
        "wrapAdd (right tail) (widen (^ tail { Nil => 0; Cons x rest => x; }))",
    );
    assert_eq!(
        compiler
            .check(examines_tail.as_bytes())
            .unwrap()
            .byte_fold_ir("bad", Target::X86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
    let after_fold = LIST_RIGHT.replace(
        "\nright\n",
        "\n\\ (xs : List U8) -> U32 = wrapAdd (right xs) 1\n",
    );
    assert_eq!(
        compiler
            .check(after_fold.as_bytes())
            .unwrap()
            .byte_fold_ir("bad", Target::X86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
}

#[test]
fn a_pure_byte_list_fold_accepts_caller_words_for_step_and_seed() {
    let compiler = Compiler::new();
    let unit = compiler.check(LIST_WORDS.as_bytes()).unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        let ir = Export::new("listWordFold", 2)
            .byte_fold_ir(&unit, target)
            .unwrap();
        assert!(ir.contains("i32 %arg0, i32 %arg1"));
        assert!(ir.contains("%acc = phi i32 [ %arg1, %entry ]"));
        assert!(ir.contains("mul i32 %acc, %arg0"));
    }
    for arity in [0, 1, 3] {
        assert_eq!(
            Export::new("listWordFold", arity)
                .byte_fold_ir(&unit, Target::X86_64)
                .unwrap_err()
                .kind,
            ErrorKind::Unsupported
        );
    }
    let wrong_word = compiler
        .check(
            br"&{ List; list; } = .std.core;
            &{ U8; U32; U64; wrapAdd; widen; } = .machine;
            step = \ (acc : U32) (byte : U8) -> U32 = wrapAdd acc (widen byte);
            \ (input : List U8) (seed : U64) -> U32 =
                list.foldLeft U8 U32 step 1 input",
        )
        .unwrap();
    assert_eq!(
        Export::new("wrongWord", 1)
            .byte_fold_ir(&wrong_word, Target::X86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
    let chosen_fold = LIST_WORDS
        .replace("wrapMul; widen;", "wrapMul; widen; eqWord;")
        .replace(
            "list.foldLeft U8 U32 (step base) seed input",
            "^ eqWord base 0 {\n\
                True => list.foldLeft U8 U32 (step base) seed input;\n\
                False => list.foldLeft U8 U32 (step base) (wrapAdd seed 1) input;\n\
            }",
        );
    assert_eq!(
        Export::new("chosen", 2)
            .byte_fold_ir(
                &compiler.check(chosen_fold.as_bytes()).unwrap(),
                Target::X86_64
            )
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
    let branching_seed = LIST_WORDS
        .replace(
            "&{ U8; U32; wrapAdd; wrapMul; widen; } = .machine;",
            r"&{ U8; U32; wrapAdd; wrapMul; widen; } = .machine;
              Nat = .std.core.Nat;
              twice = \ (n : Nat) -> U32 = ^ n {
                  Zero => 0;
                  S k => wrapAdd (twice k) 2;
              };",
        )
        .replace(
            "(step base) seed input",
            "(step base) (twice (.std.low.convert.u32.nat seed)) input",
        );
    let branched = compiler.check(branching_seed.as_bytes()).unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        let ir = Export::new("branched", 2)
            .byte_fold_ir(&branched, target)
            .unwrap();
        assert!(ir.contains("test.nat_done"));
        #[cfg(any(feature = "llvm-x86", feature = "llvm-wasm"))]
        assert!(
            !Export::new("branched", 2)
                .byte_fold_object(&branched, target)
                .unwrap()
                .is_empty()
        );
    }
}

#[test]
fn a_pure_byte_list_fold_can_finish_from_one_flat_record_state() {
    let compiler = Compiler::new();
    let unit = compiler.check(LIST_RECORD.as_bytes()).unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        let ir = unit.byte_fold_ir("listRecord", target).unwrap();
        assert_eq!(ir.matches("load i8").count(), 1);
        assert!(ir.contains("%record_acc0_0 = phi i32"));
        assert!(ir.contains("%record_acc0_1 = phi i32"));
    }
    let reordered = LIST_RECORD
        .replace(
            "&{ a = next; b = wrapAdd old.b next; }",
            "&{ b = wrapAdd old.b next; a = next; }",
        )
        .replace("&{ a = 1; b = 0; }", "&{ b = 0; a = 1; }");
    let reordered = compiler.check(reordered.as_bytes()).unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        assert_eq!(
            reordered.byte_fold_ir("listRecord", target).unwrap(),
            unit.byte_fold_ir("listRecord", target).unwrap()
        );
    }
    let chosen_field = LIST_RECORD
        .replace("wrapMul; widen;", "wrapMul; widen; eqWord;")
        .replace(
            "wrapAdd (wrapMul state.b 65536) state.a",
            "^ eqWord state.a 0 { True => state.b; False => state.a; }",
        );
    let chosen = compiler.check(chosen_field.as_bytes()).unwrap();
    assert!(chosen.byte_fold_ir("chosen", Target::X86_64).is_ok());
    let twice = LIST_RECORD.replace(
        "wrapAdd (wrapMul state.b 65536) state.a",
        "wrapAdd state.a (list.foldLeft U8 State step (&{ a = 1; b = 0; }) input).b",
    );
    assert_eq!(
        compiler
            .check(twice.as_bytes())
            .unwrap()
            .byte_fold_ir("twice", Target::X86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
    let nonflat = br"&{ List; list; } = .std.core;
        &{ U8; U32; wrapAdd; widen; } = .machine;
        State = &{ sum : U32; kept : List U8; };
        step = \ (old : State) (byte : U8) -> State =
            &{ sum = wrapAdd old.sum (widen byte); kept = old.kept; };
        \ (input : List U8) -> U32 =
            (list.foldLeft U8 State step
                (&{ sum = 0; kept = List.Nil U8; }) input).sum";
    assert_eq!(
        compiler
            .check(nonflat)
            .unwrap()
            .byte_fold_ir("nonflat", Target::X86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Unsupported
    );
    let mixed = br"&{ List; list; Bool; } = .std.core;
        &{ U8; U32; wrapAdd; } = .machine;
        State = &{ count : U32; seen : Bool; last : U8; };
        step = \ (old : State) (byte : U8) -> State =
            &{ count = wrapAdd old.count 1; seen = Bool.True; last = byte; };
        \ (input : List U8) -> U32 = {
            state = list.foldLeft U8 State step
                (&{ count = 0; seen = Bool.False; last = 0; }) input;
            ^ state.seen { True => state.count; False => 0; }
        }";
    let mixed = compiler.check(mixed).unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        let ir = mixed.byte_fold_ir("mixed", target).unwrap();
        assert_eq!(ir.matches("load i8").count(), 1);
        assert!(ir.contains("%record_acc0_1 = phi i1"));
        assert!(ir.contains("%record_acc0_2 = phi i8"));
        #[cfg(any(feature = "llvm-x86", feature = "llvm-wasm"))]
        assert!(!mixed.byte_fold_object("mixed", target).unwrap().is_empty());
    }
    let branching = br"&{ List; list; } = .std.core;
        &{ U8; U32; eqWord; wrapAdd; widen; } = .machine;
        State = &{ a : U32; b : U32; };
        step = \ (old : State) (byte : U8) -> State =
            ^ eqWord (widen byte) 0 {
                True => old;
                False => &{
                    a = wrapAdd old.a 1;
                    b = wrapAdd old.b (widen byte);
                };
            };
        \ (input : List U8) (flag : U32) -> U32 = {
            initial : State = &{
                a = ^ eqWord flag 0 { True => 1; False => 2; };
                b = 0;
            };
            state = list.foldLeft U8 State step initial input;
            wrapAdd state.a state.b
        }";
    let branching = compiler.check(branching).unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        let ir = Export::new("branching", 1)
            .byte_fold_ir(&branching, target)
            .unwrap();
        assert!(ir.contains("record_latch"));
        #[cfg(any(feature = "llvm-x86", feature = "llvm-wasm"))]
        assert!(
            !Export::new("branching", 1)
                .byte_fold_object(&branching, target)
                .unwrap()
                .is_empty()
        );
    }
}

#[test]
fn lowering_follows_the_checked_action_and_the_target() {
    let c = fixture();
    let checksum = c.check(CHECKSUM.as_bytes()).unwrap();
    let partial = CHECKSUM.replace(
        r"\ (input : Bytes) -> M U32 = bytes.foldLeft step 0 input",
        "f = bytes.foldLeft; f step 0",
    );
    let alias = c.check(partial.as_bytes()).unwrap();
    for (target, size) in [(Target::Wasm32, "i32"), (Target::X86_64, "i64")] {
        let ir = checksum.byte_fold_ir("sum", target).unwrap();
        assert_eq!(alias.byte_fold_ir("sum", target).unwrap(), ir);
        assert!(ir.contains(&format!("@sum(ptr %data, {size} %len)")));
        assert!(ir.contains(&format!("icmp ult {size} %i, %len")));
        assert_eq!(ir.matches("load i8").count(), 1);
        assert!(ir.contains("zext i8 %byte to i32"));
        assert!(ir.contains("add i32 %acc"));
    }
    for body in ["acc", "widen byte", "7", "wrapAdd acc (widen byte)"] {
        let src = CHECKSUM.replace("wrapAdd acc (widen byte)", body);
        c.check(src.as_bytes())
            .unwrap()
            .byte_fold_ir("example", Target::Wasm32)
            .unwrap();
    }
}

#[cfg(feature = "llvm-wasm")]
#[test]
fn a_saved_wasm_fold_keeps_the_exchange_buffer_clear() {
    use sigmal::{LinkInput, link_objects};
    let compiler = fixture();
    let unit = compiler.check(CHECKSUM.as_bytes()).unwrap();
    let target = Target::Wasm32;
    let fold = Export::new("sum", 0);
    let direct = fold.link_byte_fold(&unit, target).unwrap();
    let bytes = fold.byte_fold_object(&unit, target).unwrap();
    let entry = LinkInput {
        key: "entry",
        bytes: Some(&bytes),
    };
    let plain = compiler.check(b".machine.wrapAdd 40 2").unwrap();
    let word = plain.object("word", 0, target).unwrap();
    let other = LinkInput {
        key: "member",
        bytes: Some(&word),
    };
    // All objects are emitted above by this compiler. A marker belongs only
    // to a selected export in the entry, never to a supplemental object.
    unsafe {
        assert_eq!(link_objects(target, "sum", &[entry]).unwrap(), direct);
        let error = link_objects(target, "sum", &[entry, other]).unwrap_err();
        assert!(error.message.contains("one self-contained object"));
        link_objects(target, "word", &[other, entry]).unwrap();
    }
}

#[test]
fn a_byte_grant_requires_the_exact_profile() {
    let c = fixture();
    for (a, b) in [
        ("(widen byte)", "widen byte"),
        ("widen byte", "widen acc"),
        ("-> M U32", "-> U32"),
        ("input : Bytes", "input : .std.core.ByteString"),
    ] {
        let bad = CHECKSUM.replace(a, b);
        assert_eq!(
            c.check(bad.as_bytes()).unwrap_err().kind,
            ErrorKind::Invalid,
            "{bad}"
        );
    }
    let checked = c.check(CHECKSUM.as_bytes()).unwrap();
    assert!(checked.llvm_ir("sum", 2).is_err());
    assert!(checked.byte_fold_ir("memory", Target::Wasm32).is_err());
    for src in [
        include_str!("../../book/src/examples/add-two.sigmal"),
        r"&{ ... } = .machine;
          Pure = \ (A : $ { 0 }) -> $ { 0 } = A;
          foldLeft = \ (seed : U32) (_ : Bytes) -> Pure U32 = seed;
          foldLeft 0",
    ] {
        let checked = c.check(src.as_bytes()).unwrap();
        assert_eq!(
            checked
                .byte_fold_ir("checksum", Target::Wasm32)
                .unwrap_err()
                .kind,
            ErrorKind::Unsupported
        );
    }
}

#[test]
fn the_fold_step_shares_reused_arithmetic() {
    let mut step = String::from("{ a0 = widen byte; ");
    for i in 0..40 {
        step += &format!("a{} = wrapAdd a{i} a{i}; ", i + 1);
    }
    step += "wrapAdd acc a40 }";
    let source = CHECKSUM.replace("wrapAdd acc (widen byte)", &step);
    let checked = fixture().check(source.as_bytes()).unwrap();
    let ir = checked.byte_fold_ir("sum", Target::X86_64).unwrap();
    assert_eq!(ir.matches("add i32").count(), 41);
}

#[test]
fn qualified_operations_can_fill_an_inferred_parameter() {
    let c = Compiler::new();
    let check = |ty: &str, value: &str| {
        let src = format!(
            r"&{{ U32; U8; M; Bytes; }} = .machine;
            step = \ (a : U32) (b : U8) -> U32 = .machine.wrapAdd a (.machine.widen b);
            F = {ty};
            Box = \ (op : F) -> $ {{ 0 }} = #{{ Mk : Box op; }};
            unbox = \ (op : F) (x : Box op) -> F = op;
            unbox _ (Box.Mk ({value}))"
        );
        c.check(src.as_bytes())
    };
    let fold = "(U32 -> U8 -> U32) -> U32 -> Bytes -> M U32";
    let compare = "U32 -> U32 -> .std.core.Bool";
    for (ty, value) in [
        (fold, ".machine.foldBytes"),
        ("U32 -> Bytes -> M U32", ".machine.foldBytes step"),
        ("U32 -> U32 -> U32", ".machine.wrapAdd"),
        (compare, ".machine.ltWord"),
        ("U8 -> U32", ".machine.widen"),
        (".std.core.Nat -> .std.core.Sym", ".std.core.NatSym"),
        (".std.core.Text -> .std.core.Sym", ".std.core.TextSym"),
        (
            ".std.core.ByteString -> .std.core.Sym",
            ".std.core.BytesSym",
        ),
    ] {
        check(ty, value).unwrap();
    }
    for (ty, value) in [(fold, ".machine.widen"), (compare, ".machine.wrapAdd")] {
        let error = check(ty, value).unwrap_err();
        assert_eq!(error.kind, ErrorKind::Invalid);
        assert!(error.message.contains("expected type"), "{error}");
    }
}

#[test]
fn a_slice_fold_accepts_a_word_backed_seed_in_each_arm() {
    let source = include_str!("../../book/src/examples/byte-fold-nat-seed.sigmal");
    let unit = Compiler::new().check(source.as_bytes()).unwrap();
    let binding = Export::new("byteSeedFold", 1);
    for target in [Target::X86_64, Target::Wasm32] {
        let ir = binding.byte_fold_ir(&unit, target).unwrap();
        assert!(ir.contains("nat_test"));
        assert_eq!(
            ir.lines()
                .filter(|line| line.starts_with("test.nat_done") && line.ends_with(':'))
                .count(),
            2
        );
        #[cfg(feature = "llvm")]
        binding.byte_fold_object(&unit, target).unwrap();
    }
    let step_fold = source.replace(
        "wrapAdd sum (widen byte)",
        "wrapAdd sum (twice (.std.low.convert.u32.nat (widen byte)))",
    );
    assert_ne!(step_fold, source);
    let unit = Compiler::new().check(step_fold.as_bytes()).unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        binding.byte_fold_ir(&unit, target).unwrap();
        #[cfg(feature = "llvm")]
        binding.byte_fold_object(&unit, target).unwrap();
    }
}

#[test]
fn a_slice_fold_step_can_run_a_word_backed_fold() {
    let source = include_str!("../../book/src/examples/byte-fold-nat-step.sigmal");
    let unit = Compiler::new().check(source.as_bytes()).unwrap();
    let binding = Export::new("byteStepFold", 0);
    for target in [Target::X86_64, Target::Wasm32] {
        let ir = binding.byte_fold_ir(&unit, target).unwrap();
        assert!(ir.contains("nat_test"));
        assert!(ir.contains("choice_join"));
        assert!(ir.contains("%fold_step"));
        #[cfg(feature = "llvm")]
        binding.byte_fold_object(&unit, target).unwrap();
    }
    let unsupported = source.replace(
        "S k => wrapAdd (weigh sum k) sum;",
        "S k => ^ k { Zero => 1; S _ => wrapAdd (weigh sum k) sum; };",
    );
    assert_ne!(unsupported, source);
    let unit = Compiler::new().check(unsupported.as_bytes()).unwrap();
    assert_eq!(
        binding
            .byte_fold_ir(&unit, Target::X86_64)
            .unwrap_err()
            .kind,
        ErrorKind::Limit
    );
}

#[test]
fn a_selected_step_can_run_a_word_backed_fold() {
    let source = include_str!("../../book/src/examples/byte-fold-selected-step.sigmal");
    let unit = Compiler::new().check(source.as_bytes()).unwrap();
    let binding = Export::new("byteStepSelected", 2);
    for target in [Target::X86_64, Target::Wasm32] {
        let ir = binding.byte_fold_ir(&unit, target).unwrap();
        assert!(ir.contains("nat_test"));
        #[cfg(feature = "llvm")]
        binding.byte_fold_object(&unit, target).unwrap();
    }
    let nested = source.replace(
        "foldBytes (^ eqWord flag 0 { True => heavy; False => plain; }) 0 input",
        "foldBytes (\\ (sum : U32) (byte : U8) -> U32 =\n        wrapAdd sum ((^ eqWord flag 0 { True => heavy; False => plain; }) sum byte)) 0 input",
    );
    assert_ne!(nested, source);
    let unit = Compiler::new().check(nested.as_bytes()).unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        binding.byte_fold_ir(&unit, target).unwrap();
        #[cfg(feature = "llvm")]
        binding.byte_fold_object(&unit, target).unwrap();
    }
    let folded_selector = source
        .replace(
            "wrapAdd (weigh sum (.std.low.convert.u32.nat count)) (widen byte)",
            "wrapAdd (wrapAdd sum sum) (widen byte)",
        )
        .replace(
            "eqWord flag 0",
            "eqWord (weigh 1 (.std.low.convert.u32.nat flag)) 1",
        );
    assert_ne!(folded_selector, source);
    let unit = Compiler::new().check(folded_selector.as_bytes()).unwrap();
    for target in [Target::X86_64, Target::Wasm32] {
        assert!(
            binding
                .byte_fold_ir(&unit, target)
                .unwrap()
                .contains("nat_test")
        );
        #[cfg(feature = "llvm")]
        binding.byte_fold_object(&unit, target).unwrap();
    }
}

#[test]
fn byte_folds_check_every_word_parameter_and_the_result() {
    let c = Compiler::new();
    let source = include_str!("../../book/src/examples/crc32-update.sigmal");
    let update = c.check(source.as_bytes()).unwrap();
    let export = Export::new("crcUpdate", 1);
    let selected = source.replace(
        "foldBytes step previous input",
        "^ eqWord previous 0 { True => foldBytes step 0 input; False => foldBytes step previous input; }",
    );
    let selected = c.check(selected.as_bytes()).unwrap();
    for target in [Target::Wasm32, Target::X86_64] {
        let branches = export.byte_fold_ir(&selected, target).unwrap();
        assert_eq!(branches.matches("ret i32 ").count(), 2);
        let ir = export.byte_fold_ir(&update, target).unwrap();
        assert!(ir.contains("i32 %arg0)"));
        assert!(ir.contains("%acc = phi i32 [ %arg0, %entry ]"));
        assert_eq!(ir.matches("load i8").count(), 1);
        assert_eq!(ir.matches("lshr i32").count(), 8);
        for n in [0, 2, 63, usize::MAX] {
            let wrong = Export::new("crcUpdate", n);
            assert_eq!(
                wrong.byte_fold_ir(&update, target).unwrap_err().kind,
                ErrorKind::Unsupported
            );
        }
        let imported = Export {
            import_u32: Some("other"),
            ..export
        };
        assert!(imported.byte_fold_ir(&update, target).is_err());
        assert!(update.byte_fold_ir("crcUpdate", target).is_err());
    }
    for src in [
        source.replace(
            "(input : Bytes) (previous : U32)",
            "(previous : U32) (input : Bytes)",
        ),
        source
            .replace("previous : U32", "previous : U8")
            .replace("step previous", "step (widen previous)"),
        source.replace("M U32 = foldBytes step previous input", "U32 = previous"),
    ] {
        let unit = c.check(src.as_bytes()).unwrap();
        assert_eq!(
            export.byte_fold_ir(&unit, Target::Wasm32).unwrap_err().kind,
            ErrorKind::Unsupported
        );
    }
}

#[test]
fn slice_and_count_leave_room_for_62_words() {
    let unit = Compiler::new()
        .check(include_bytes!(
            "../../book/src/examples/fold-arguments.sigmal"
        ))
        .unwrap();
    for target in [Target::Wasm32, Target::X86_64] {
        let ir = Export::new("wide", 62).byte_fold_ir(&unit, target).unwrap();
        let (seed, step) = ir.split_once("loop:\n").unwrap();
        assert!(seed.contains("sub i32 %arg0, %arg61"));
        assert!(seed.contains("select i1"));
        assert!(!seed.contains("load i8"));
        assert!(step.contains("mul i32 %acc, %arg61"));
        assert!(step.contains("select i1"));
        #[cfg(feature = "llvm")]
        assert!(
            !Export::new("wide", 62)
                .link_byte_fold(&unit, target)
                .unwrap()
                .is_empty()
        );
    }
    assert!(Export::new("wide", 63).validate_byte_fold().is_err());
}

#[test]
fn a_choice_of_actions_branches_before_reading_the_slice() {
    let source = include_str!("../../book/src/examples/byte-digest.sigmal");
    let c = Compiler::new();
    let unit = c.check(source.as_bytes()).unwrap();
    let export = Export::new("byteDigest", 2);
    for (target, width) in [(Target::Wasm32, "i32"), (Target::X86_64, "i64")] {
        let ir = export.byte_fold_ir(&unit, target).unwrap();
        let (entry, rest) = ir.split_once("  br i1 ").unwrap();
        assert!(entry.contains("icmp eq i32 %arg0, 0"));
        assert!(!entry.contains("load "));
        assert_eq!(rest.matches("load i8").count(), 2);
        assert_eq!(rest.matches("ret i32 ").count(), 2);
        assert_eq!(rest.matches(&format!("icmp ult {width} ")).count(), 2);
        assert_eq!(rest.matches(", %len\n").count(), 2);
        assert!(rest.contains("phi i32 [ 0,"));
        assert!(rest.contains("phi i32 [ %arg1,"));
        assert!(rest.contains("xor i32") && rest.contains("mul i32"));
        #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86"))]
        if target.require_backend().is_ok() {
            assert!(!export.link_byte_fold(&unit, target).unwrap().is_empty());
        }
    }
    // A pure word is not a read action, even in an arm the caller never uses.
    let bad = source.replace("foldBytes update seed input", "seed");
    assert_eq!(
        c.check(bad.as_bytes()).unwrap_err().kind,
        ErrorKind::Invalid
    );
}

#[test]
fn a_selected_partial_fold_gets_the_original_input() {
    let source = br"&{ ... } = .machine;
        add = \ (s : U32) (b : U8) -> U32 = wrapAdd s (widen b);
        \ (input : Bytes) (n : U32) -> M U32 = {
            zero = eqWord n 0;
            f = ^ zero {
                True => foldBytes add 7;
                False => ^ zero {
                    True => foldBytes add 777;
                    False => ^ eqWord n 1 { True => foldBytes add 10; False => foldBytes add 13; };
                };
            };
            borrowed = ^ zero { True => &{ buf = input; }; False => &{ buf = input; }; };
            f borrowed.buf
        }";
    let unit = Compiler::new().check(source).unwrap();
    let export = Export::new("sum", 1);
    for target in [Target::Wasm32, Target::X86_64] {
        let ir = export.byte_fold_ir(&unit, target).unwrap();
        assert_eq!(ir.matches("ret i32 ").count(), 3);
        for seed in [7, 10, 13] {
            assert!(ir.contains(&format!("phi i32 [ {seed},")));
        }
        assert!(!ir.contains("777"));
        #[cfg(any(feature = "llvm-wasm", feature = "llvm-x86"))]
        if target.require_backend().is_ok() {
            export.byte_fold_object(&unit, target).unwrap();
        }
    }
}

#[test]
fn expanding_shared_choices_of_folds_consumes_the_emission_budget() {
    let mut source = String::from(
        r"&{ ... } = .machine;
        add = \ (s : U32) (b : U8) -> U32 = wrapAdd s (widen b);
        \ (input : Bytes) (mask : U32) -> M U32 = {
            a0 = foldBytes add 0 input;
            a1 = foldBytes add 1 input;",
    );
    for i in 2..=20 {
        source.push_str(&format!(
            "a{i} = ^ eqWord (bitAnd mask {}) 0 {{ True => a{}; False => a{}; }};",
            1 << i,
            i - 1,
            i - 2
        ));
    }
    source.push_str("a20 }");
    let unit = Compiler::new().check(source.as_bytes()).unwrap();
    let error = Export::new("expanding", 1)
        .byte_fold_ir(&unit, Target::Wasm32)
        .unwrap_err();
    assert_eq!(error.kind, ErrorKind::Limit);
}
