// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
use sigmal::{Compiler, ErrorKind, ProviderError, RawStore};
use std::{
    num::NonZeroUsize,
    sync::{
        Arc, Mutex,
        atomic::{AtomicU64, Ordering},
    },
};

#[derive(Clone)]
struct Memory {
    bytes: Arc<Mutex<Vec<u8>>>,
    advertised: Arc<AtomicU64>,
    quantum: usize,
}

impl RawStore for Memory {
    fn len(&self) -> u64 {
        self.advertised.load(Ordering::Relaxed)
    }

    fn read_at(
        &self,
        offset: u64,
        output: &mut [u8],
    ) -> Result<Option<NonZeroUsize>, ProviderError> {
        let bytes = self.bytes.lock().map_err(|_| ProviderError::Failed)?;
        let start = usize::try_from(offset).map_err(|_| ProviderError::Failed)?;
        let remaining = bytes.get(start..).unwrap_or_default();
        let count = remaining.len().min(output.len()).min(self.quantum);
        output[..count].copy_from_slice(&remaining[..count]);
        Ok(NonZeroUsize::new(count))
    }
}

fn memory(bytes: &[u8], quantum: usize) -> Memory {
    Memory {
        bytes: Arc::new(Mutex::new(bytes.to_vec())),
        advertised: Arc::new(AtomicU64::new(bytes.len() as u64)),
        quantum,
    }
}

#[test]
fn an_unused_store_does_not_spend_the_selected_unit_budget() {
    let mut compiler = Compiler::new();
    compiler.limits.resolver_bytes = 4;
    compiler
        .add_raw_store("asset", memory(b"abcde", 2))
        .unwrap();
    assert_eq!(compiler.check(b"0").unwrap().as_nat(), Some(0));
    assert_eq!(
        compiler.check(b".asset").unwrap_err().kind,
        ErrorKind::Limit
    );
    compiler.limits.resolver_bytes = 5;
    assert_eq!(
        compiler
            .check(b".std.core.bytes.length (.asset)")
            .unwrap()
            .as_nat(),
        Some(5)
    );
}

#[test]
fn stored_raw_matches_resident_proof_bytes() {
    #[cfg(target_has_atomic = "ptr")]
    fn assert_send_sync<T: Send + Sync>() {}
    #[cfg(target_has_atomic = "ptr")]
    assert_send_sync::<sigmal::RetainedSession>();
    fn assert_unwind_safe<T: std::panic::RefUnwindSafe>() {}
    assert_unwind_safe::<Compiler>();
    assert_unwind_safe::<sigmal::RetainedSession>();

    let payload = b"A\0\xffz";
    let mut resident = Compiler::new();
    resident.add_raw_unit("asset", payload.to_vec()).unwrap();
    let expected = resident
        .check(b".asset")
        .unwrap()
        .into_proof_package()
        .unwrap();

    let mut stored = Compiler::new();
    stored.add_raw_store("asset", memory(payload, 1)).unwrap();
    let checked = stored.check(b".asset").unwrap();

    let proof = br#"&{ ByteString; bytes; } = .std.core;
        Eq = \ (A : $ { 0 }) (x : A) (y : A) -> $ { 0 } = #{ Refl : Eq A x x; };
        witness : Eq ByteString (.asset) b"A\0\xffz" = Eq.Refl ByteString (.asset);
        bytes.length (.asset)"#;
    assert_eq!(stored.check(proof).unwrap().as_nat(), Some(4));
    let length = b".std.core.bytes.length (.asset)";
    assert_eq!(
        stored.check(length).unwrap().into_interface().unwrap(),
        resident.check(length).unwrap().into_interface().unwrap()
    );
    drop(stored);
    assert_eq!(checked.into_proof_package().unwrap(), expected);
}

#[test]
fn a_changed_or_truncated_store_cannot_supply_a_checked_value() {
    let source = memory(b"ABCD", 2);
    let mut compiler = Compiler::new();
    compiler.add_raw_store("asset", source.clone()).unwrap();
    let checked = compiler.check(b".asset").unwrap();
    source.bytes.lock().unwrap()[0] = b'Z';
    assert_eq!(
        checked.into_proof_package().unwrap_err().kind,
        ErrorKind::ProviderFailed
    );

    let source = memory(b"ABCD", 2);
    let mut compiler = Compiler::new();
    compiler.add_raw_store("asset", source.clone()).unwrap();
    let checked = compiler.check(b".asset").unwrap();
    source.advertised.store(5, Ordering::Relaxed);
    assert_eq!(
        checked.into_proof_package().unwrap_err().kind,
        ErrorKind::ProviderFailed
    );

    let mut compiler = Compiler::new();
    let short = memory(b"AB", 1);
    short.advertised.store(3, Ordering::Relaxed);
    compiler.add_raw_store("asset", short).unwrap();
    assert_eq!(
        compiler.check(b".asset").unwrap_err().kind,
        ErrorKind::ProviderFailed
    );

    let mut compiler = Compiler::new();
    let long = memory(b"ABCD", 4);
    long.advertised.store(3, Ordering::Relaxed);
    compiler.add_raw_store("asset", long).unwrap();
    assert_eq!(
        compiler.check(b".asset").unwrap_err().kind,
        ErrorKind::ProviderFailed
    );
}

#[test]
fn multichunk_raw_values_compare_by_bytes_and_detect_changed_ranges() {
    let mut bytes = vec![b'A'; 2 * 65_536 + 1];
    bytes[65_536] = b'B';
    bytes[2 * 65_536] = b'C';
    let proof = br#"&{ ByteString; } = .std.core;
        Eq = \ (A : $ { 0 }) (x : A) (y : A) -> $ { 0 } = #{ Refl : Eq A x x; };
        witness : Eq ByteString (.left) (.right) = Eq.Refl ByteString (.left);
        0"#;

    let mut compiler = Compiler::new();
    compiler
        .add_raw_store("left", memory(&bytes, 4096))
        .unwrap();
    compiler
        .add_raw_store("right", memory(&bytes, 127))
        .unwrap();
    assert_eq!(compiler.check(proof).unwrap().as_nat(), Some(0));

    let mut different = bytes.clone();
    *different.last_mut().unwrap() = b'D';
    let mut compiler = Compiler::new();
    compiler
        .add_raw_store("left", memory(&bytes, 4096))
        .unwrap();
    compiler
        .add_raw_store("right", memory(&different, 127))
        .unwrap();
    assert_eq!(compiler.check(proof).unwrap_err().kind, ErrorKind::Invalid);

    let source = memory(&bytes, 4096);
    let mut compiler = Compiler::new();
    compiler.add_raw_store("asset", source.clone()).unwrap();
    let checked = compiler.check(b".asset").unwrap();
    source.bytes.lock().unwrap()[65_536] = b'Z';
    assert_eq!(
        checked.into_proof_package().unwrap_err().kind,
        ErrorKind::ProviderFailed
    );
}

#[test]
fn a_large_stored_sibling_does_not_block_exact_owner_interface() {
    struct Fill;
    impl RawStore for Fill {
        fn len(&self) -> u64 {
            16 * 1024 * 1024 + 1
        }

        fn read_at(
            &self,
            offset: u64,
            output: &mut [u8],
        ) -> Result<Option<NonZeroUsize>, ProviderError> {
            let count = output.len().min(self.len().saturating_sub(offset) as usize);
            output[..count].fill(b'A');
            Ok(NonZeroUsize::new(count))
        }
    }

    let mut compiler = Compiler::new();
    compiler.limits.resolver_bytes = 32 * 1024 * 1024;
    compiler.limits.steps = 1 << 27;
    compiler.add_raw_store("asset", Fill).unwrap();
    let source = b"r = &{ data = .asset; T = #@{} { C; }; }; r.T";
    assert!(
        !compiler
            .check(source)
            .unwrap()
            .into_interface()
            .unwrap()
            .is_empty()
    );
}
