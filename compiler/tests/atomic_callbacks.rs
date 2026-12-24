// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind, Export, Operation::CallbackU32};

const SOURCE: &str = include_str!("../../book/src/examples/atomic-callback.sigmal");

#[test]
fn an_atomic_handler_uses_the_existing_callback_binding() {
    let checked = Compiler::new().check(SOURCE.as_bytes()).unwrap();
    let entry = Export::new("ticket", 0)
        .with_operations(&[("next", CallbackU32(0))])
        .unwrap();
    let ir = entry.llvm_ir(&checked).unwrap();
    assert!(ir.contains("define i32 @ticket(ptr %ptr0, ptr %ptr1)"));
    assert!(ir.contains("%import = call i32 %ptr0(ptr %ptr1) nobuiltin"));
    assert!(ir.contains("ret i32 %import"));
    assert_eq!(ir.matches(" call ").count(), 1);
    assert!(!ir.contains("readonly") && !ir.contains("noalias"));

    let wrong = Export::new("ticket", 0)
        .with_operations(&[("next", CallbackU32(1))])
        .unwrap();
    assert_eq!(
        wrong.llvm_ir(&checked).unwrap_err().kind,
        ErrorKind::Unsupported
    );
}

#[cfg(all(feature = "llvm-x86", target_arch = "x86_64", target_os = "linux"))]
#[test]
fn two_callers_receive_distinct_tickets_from_one_host_counter() {
    use sigmal::Target;
    use std::{fs, process::Command};

    let checked = Compiler::new().check(SOURCE.as_bytes()).unwrap();
    let entry = Export::new("ticket", 0)
        .with_operations(&[("next", CallbackU32(0))])
        .unwrap();
    let dir = std::env::temp_dir().join(format!("sigmal-atomic-callback-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    let object = dir.join("ticket.o");
    fs::write(&object, entry.object(&checked, Target::X86_64).unwrap()).unwrap();
    let executable = dir.join("check-atomic-callback");
    // Host rustc must not search the target's musl archives.
    let status = Command::new("rustc")
        .arg("--edition=2024")
        .arg(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../book/src/examples/check-atomic-callback.rs"
        ))
        .arg("-C")
        .arg(format!("link-arg={}", object.display()))
        .arg("-o")
        .arg(&executable)
        .env_remove("LIBRARY_PATH")
        .status()
        .unwrap();
    assert!(status.success());
    assert!(Command::new(&executable).status().unwrap().success());
    fs::remove_dir_all(dir).unwrap();
}
