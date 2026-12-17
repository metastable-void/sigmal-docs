// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! An OVMF boot path for the two trusted x86-64 QEMU test kernels.
#![no_std]
#![no_main]

use core::{arch::asm, ptr, slice};
use r_efi::efi;

const PAGE: usize = 4096;
const LARGE: usize = 2 << 20;
const KERNEL: &[u8] = include_bytes!(env!("SIGMAL_KERNEL"));

fn log(bytes: &[u8]) {
    for &byte in bytes {
        unsafe { asm!("out dx, al", in("dx") 0xe9u16, in("al") byte) };
    }
}

#[panic_handler]
fn panic(info: &core::panic::PanicInfo) -> ! {
    log(b"Sigmal loader failed\n");
    if let Some(reason) = info.message().as_str() {
        log(reason.as_bytes());
        log(b"\n");
    }
    unsafe { asm!("out dx, eax", "ud2", in("dx") 0xf4u16, in("eax") 1u32, options(noreturn)) }
}

fn word(b: &[u8], i: usize) -> usize {
    u32::from_le_bytes(b[i..][..4].try_into().unwrap()) as usize
}

fn address(b: &[u8], i: usize) -> usize {
    usize::from_le_bytes(b[i..][..8].try_into().unwrap())
}

fn segments(kind: usize) -> impl Iterator<Item = &'static [u8]> {
    let start = address(KERNEL, 32);
    let count = u16::from_le_bytes(KERNEL[56..58].try_into().unwrap()) as usize;
    KERNEL[start..][..56 * count]
        .as_chunks::<56>()
        .0
        .iter()
        .map(|header| header.as_slice())
        .filter(move |p| word(p, 0) == kind)
}

fn contents(p: &[u8]) -> &'static [u8] {
    &KERNEL[address(p, 8)..][..address(p, 32)]
}

// The Xen PVH note and the Sigmal note can share one PT_NOTE segment.
fn handoff() -> (usize, usize, usize) {
    assert_eq!(&KERNEL[..7], b"\x7fELF\x02\x01\x01");
    assert_eq!(word(KERNEL, 16), 2 | (62 << 16)); // x86-64 ET_EXEC
    assert_eq!(&KERNEL[54..56], &56u16.to_le_bytes());
    for mut note in segments(4).map(contents) {
        while !note.is_empty() {
            let name = word(note, 0);
            let size = word(note, 4);
            let data = &note[12 + name.next_multiple_of(4)..];
            if &note[12..][..name] == b"Sigmal\0" {
                assert_eq!((word(note, 8), size), (1, 16));
                let root = word(data, 4);
                assert_eq!(word(data, 8), root + 2 * PAGE);
                return (word(data, 0), root, word(data, 12) << 20);
            }
            note = &data[size.next_multiple_of(4)..];
        }
    }
    panic!("missing Sigmal ELF note, rebuild the compiler kernel");
}

fn prepare(ram: &mut [u8], root: usize, entry: usize) {
    let base = ram.as_ptr() as usize;
    let size = ram.len();
    let mut executable = false;
    for p in segments(1) {
        let start = address(p, 16);
        let dst = &mut ram[start..][..address(p, 40)];
        let src = contents(p);
        dst[..src.len()].copy_from_slice(src);
        executable |= word(p, 4) & 1 != 0 && (start..start + src.len()).contains(&entry);
    }
    assert!(executable);

    // boot.S reserves three consecutive zeroed pages. Map the allocated
    // block at virtual zero. Keep the loader mapped for the jump after CR3.
    assert!(root.is_multiple_of(PAGE));
    let tables = &mut ram[root..][..3 * PAGE];
    assert!(tables.iter().all(|b| *b == 0));
    let mut put = |offset: usize, value: usize| {
        tables[offset..][..8].copy_from_slice(&value.to_le_bytes());
    };
    put(0, (base + root + PAGE) | 3);
    put(PAGE, (base + root + 2 * PAGE) | 3);
    for i in 0..512 {
        let address = i * LARGE;
        let frame = if address < size {
            base + address
        } else {
            address
        };
        put(2 * PAGE + 8 * i, frame | 0x83);
    }
}

/// # Safety
/// OVMF must supply the current image handle and a valid system table
/// on the sole boot CPU. The embedded kernel executes with full privileges.
#[unsafe(no_mangle)]
pub unsafe extern "efiapi" fn efi_main(
    image: efi::Handle,
    table: *const efi::SystemTable,
) -> efi::Status {
    let services = unsafe { &*(*table).boot_services };
    let (entry, root, size) = handoff();
    assert!(
        size.is_multiple_of(LARGE) && (16 << 20..1 << 30).contains(&size),
        "expected an even kernel size in MiB below the 1 GiB boot mapping"
    );
    let mut allocation = 0;
    let pages = size / PAGE + LARGE / PAGE - 1;
    assert_eq!(
        (services.allocate_pages)(
            efi::ALLOCATE_ANY_PAGES,
            efi::LOADER_DATA,
            pages,
            &mut allocation
        ),
        efi::Status::SUCCESS
    );
    let base = (allocation as usize).next_multiple_of(LARGE);
    assert!(base != 0 && base + size <= 1 << 30);
    // The extra pages cover alignment. Only touch our allocation. The kernel
    // needs a zeroed BSS, including the empty leaf entries of its page tables.
    unsafe {
        ptr::write_bytes(base as *mut u8, 0, size);
        prepare(
            slice::from_raw_parts_mut(base as *mut u8, size),
            root,
            entry,
        );
    }

    // OVMF runs this test with four levels of paging below 1 GiB.
    let pc: usize;
    let cr4: usize;
    unsafe { asm!("lea {}, [rip + 2f]", "2: mov {}, cr4", out(reg) pc, out(reg) cr4) };
    assert!((size..1 << 30).contains(&pc) && cr4 & (1 << 12) == 0);

    // After the first attempt firmware may have partly shut down. Only
    // refresh the map and retry. Never return to firmware after success.
    const MAP_SIZE: usize = 64 << 10;
    static mut MAP: [u64; MAP_SIZE / 8] = [0; MAP_SIZE / 8];
    let get_map = services.get_memory_map;
    let exit = services.exit_boot_services;
    for attempt in 0..2 {
        let (mut bytes, mut key, mut stride, mut version) = (MAP_SIZE, 0, 0, 0);
        let status = get_map(
            &mut bytes,
            (&raw mut MAP).cast(),
            &mut key,
            &mut stride,
            &mut version,
        );
        assert_eq!(status, efi::Status::SUCCESS);
        // The self-test forces OVMF to exercise the retry.
        if cfg!(stale_key) && attempt == 0 {
            key = key.wrapping_add(1);
        }
        let status = exit(image, key);
        if attempt == 0 && status == efi::Status::INVALID_PARAMETER {
            log(b"Refreshing the UEFI memory map\n");
            continue;
        }
        assert_eq!(status, efi::Status::SUCCESS);
        unsafe { asm!("cli", "cld") };
        log(b"Left UEFI boot services\n");
        // Flush global translations too. No stack access between replacing
        // the firmware page tables and installing boot_top in handoff.S.
        unsafe {
            asm!("mov cr4, {}", "mov cr3, {}", "jmp {}",
                in(reg) cr4 & !(1 << 7), in(reg) base + root, in(reg) entry, options(noreturn))
        }
    }
    unreachable!()
}
