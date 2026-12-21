// SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
//! The subset of the x86-64 Linux ABI used by this static runtime.
//! All code runs at ring zero. Only the test program may call these services.
use crate::{exit, write};
use core::arch::asm;

const PAGE: usize = 4096;
include!(concat!(env!("WIRE_OBJECTS"), "/memory.rs"));
const MAP_END: usize = RAM - (4 << 20);
const TABLES: usize = RAM / (512 * PAGE);

unsafe extern "C" {
    static mut pd: [usize; 512];
    static mut app_stack: u8;
    static mut app_top: u8;
    static _end: u8;
    static __ehdr_start: [u8; 64];
    fn _start() -> !;
}

#[repr(align(4096))]
struct Tables([usize; RAM / PAGE]);
static mut PAGES: Tables = Tables([0; RAM / PAGE]);

// One CPU, interrupts disabled. No call into libc is safe inside a service.
static mut PHYSICAL_BASE: usize = 0;
static mut BRK: usize = 0;
static mut MAPPED: usize = 0;
static mut PEAK: usize = 0;
static mut COMPILING: bool = false;
static mut SIGNAL_MASK: u64 = 0;

pub fn start_compilation() {
    unsafe { COMPILING = true }
}

fn heap_start() -> usize {
    (&raw const _end as usize).next_multiple_of(PAGE)
}

fn entry(address: usize) -> *mut usize {
    assert!(address < RAM);
    unsafe { (&raw mut PAGES.0).cast::<usize>().add(address / PAGE) }
}

unsafe fn set_page(address: usize, flags: usize) {
    unsafe {
        let value = if flags == 0 {
            0
        } else {
            (PHYSICAL_BASE + address) | flags
        };
        entry(address).write_volatile(value);
        asm!("invlpg [{}]", in(reg) address);
    }
}

// The boot CPU installs each trusted section once. Check the page
// before writing so a second call reports a failure instead of faulting.
pub unsafe fn install(slot: usize, code: &[u8]) -> *const u8 {
    #[repr(align(4096))]
    struct Code([u8; PAGE]);
    static mut CODE: [Code; 28] = [const { Code([0; PAGE]) }; 28];
    assert!(!code.is_empty() && code.len() <= PAGE);
    unsafe {
        let p = (&raw mut CODE[slot].0).cast::<u8>();
        assert_eq!(entry(p as usize).read_volatile() & 3, 3);
        core::ptr::copy_nonoverlapping(code.as_ptr(), p, code.len());
        p.add(code.len()).write_bytes(0xcc, PAGE - code.len()); // INT3 padding
        set_page(p as usize, 1);
        assert_eq!(entry(p as usize).read_volatile() & 3, 1);
        let cr0: usize;
        asm!("mov {}, cr0", out(reg) cr0);
        assert_ne!(cr0 & (1 << 16), 0); // Supervisor writes respect read-only pages.
        p.cast_const()
    }
}

// Non-present page with a software flag. The allocator cannot reuse it
// until munmap, and mprotect can distinguish it from a free page.
const RESERVED: usize = 1 << 9;

unsafe fn enable_page(page: usize) {
    unsafe {
        set_page(page, 3);
        for word in (page..page + PAGE).step_by(8) {
            (word as *mut u64).write_volatile(0);
        }
    }
}

unsafe fn map(size: usize, writable: bool) -> isize {
    if size == 0 || size > MAP_END - MAP_START {
        return -12;
    }
    let size = size.next_multiple_of(PAGE);
    let mut start = MAP_START;
    for address in (MAP_START..MAP_END).step_by(PAGE) {
        if unsafe { entry(address).read_volatile() } != 0 {
            start = address + PAGE;
        } else if address + PAGE - start == size {
            for page in (start..start + size).step_by(PAGE) {
                unsafe {
                    if writable {
                        enable_page(page);
                    } else {
                        set_page(page, RESERVED);
                    }
                }
            }
            unsafe { MAPPED += size };
            return start as isize;
        }
    }
    -12
}

fn number(name: &[u8], mut n: usize) {
    write(0xe9, name);
    let mut digits = [0; 20];
    let mut i = digits.len();
    loop {
        i -= 1;
        digits[i] = b'0' + (n % 10) as u8;
        n /= 10;
        if n == 0 {
            break;
        }
    }
    write(0xe9, &digits[i..]);
    write(0xe9, b"\n");
}

#[unsafe(no_mangle)]
unsafe extern "C" fn host_call(
    a: usize,
    b: usize,
    c: usize,
    d: usize,
    e: usize,
    offset: usize,
    nr: usize,
) -> isize {
    // The entry stub passes the six syscall registers and the call number.
    unsafe {
        let answer = match nr {
            12 => {
                // brk
                // A protected first page must stay below the break.
                let start = heap_start();
                let floor = if entry(start).read_volatile() == 0 {
                    start + PAGE
                } else {
                    start
                };
                if (floor..MAP_START).contains(&a) {
                    for p in BRK..a {
                        (p as *mut u8).write_volatile(0);
                    }
                    BRK = a;
                }
                BRK as isize
            }
            // musl guards its first heap page with a fixed anonymous
            // PROT_NONE mapping. No other fixed address is available.
            9 if !COMPILING
                && a == heap_start()
                && b == PAGE
                && c == 0
                && d == 0x32
                && e as i32 == -1
                && offset == 0
                && a + PAGE <= BRK =>
            {
                set_page(a, 0);
                a as isize
            }
            // If brk cannot grow, musl reserves anonymous PROT_NONE
            // pages and enables one metadata page at a time.
            9 if a == 0 && matches!(c, 0 | 3) && d == 0x22 && e as i32 == -1 && offset == 0 => {
                map(b, c == 3)
            }
            10 if a.is_multiple_of(PAGE)
                && (MAP_START..MAP_END).contains(&a)
                && b == PAGE
                && c == 3
                && entry(a).read_volatile() & RESERVED != 0 =>
            {
                enable_page(a);
                0
            }
            11 if a.is_multiple_of(PAGE)
                && (MAP_START..MAP_END).contains(&a)
                && b > 0
                && b <= MAP_END - a =>
            {
                for page in (a..a + b).step_by(PAGE) {
                    if entry(page).read_volatile() != 0 {
                        set_page(page, 0);
                        MAPPED -= PAGE;
                    }
                }
                0
            }
            10 if a.is_multiple_of(PAGE) && c == 1 && a < MAP_START && b <= MAP_START - a => {
                // Check the whole range before changing any relocated data.
                let pages = (a..a + b).step_by(PAGE);
                if pages.clone().any(|p| entry(p).read_volatile() & 1 == 0) {
                    return -12;
                }
                for page in pages {
                    set_page(page, 1);
                }
                0
            }
            158 if a == 0x1002 => {
                // ARCH_SET_FS for thread-local storage
                asm!("wrmsr", in("ecx") 0xc0000100u32, in("eax") b as u32, in("edx") (b >> 32) as u32);
                0
            }
            218 => 1, // set_tid_address
            318 => {
                // Deterministic test bytes. These have no entropy.
                for i in 0..b {
                    (a as *mut u8)
                        .add(i)
                        .write_volatile((i as u8).wrapping_add(1).wrapping_mul(43));
                }
                b as isize
            }
            // rt_sigprocmask. The single thread can save and restore
            // its mask during shutdown. The kernel delivers no signals.
            14 if d == 8 && (b == 0 || a <= 2) => {
                let prior = SIGNAL_MASK;
                if b != 0 {
                    let mask = (b as *const u64).read_unaligned();
                    const UNBLOCKABLE: u64 = (1 << 8) | (1 << 18); // SIGKILL, SIGSTOP
                    SIGNAL_MASK = match a {
                        0 => prior | mask,
                        1 => prior & !mask,
                        _ => mask,
                    } & !UNBLOCKABLE;
                }
                if c != 0 {
                    (c as *mut u64).write_unaligned(prior);
                }
                0
            }
            25 => -12, // mremap unavailable. The allocator can copy the data.
            // clock_gettime(CLOCK_REALTIME) during EFI linking. Use the
            // Unix epoch for both boots, independent of the host clock.
            228 if a == 0 && b != 0 => {
                (b as *mut [i64; 2]).write_unaligned([0, 0]);
                0
            }
            228 | 273 | 334 => -38, // No other clocks, robust list or restartable sequences.
            302 if a == 0 && b == 3 && c == 0 && d != 0 => {
                // stack limits
                let size = &raw const app_top as usize - &raw const app_stack as usize;
                (d as *mut usize).write(size);
                (d as *mut usize).add(1).write(size);
                0
            }
            202 if b & 127 == 1 => 0, // futex wake, no waiters
            202 if b & 127 == 0 && (a as *const u32).read_volatile() != c as u32 => -11,
            204 if a == 0 && b >= 8 && c != 0 => {
                // one CPU
                (c as *mut usize).write(1);
                8
            }
            72 if !COMPILING && a <= 2 && b == 1 => -9, // fcntl(F_GETFD)
            5 | 8 | 16 if !COMPILING => -9,             // no descriptors at startup
            257 | 267 if !COMPILING => -2,              // no paths at startup
            60 | 231 if COMPILING && a == 0 => {
                number(b"peak heap and mappings in bytes ", PEAK);
                let top = &raw const app_top as usize;
                let mut p = &raw const app_stack as usize;
                while p < top && (p as *const u8).read_volatile() == 0xa5 {
                    p += 1;
                }
                if p == &raw const app_stack as usize {
                    exit(4);
                }
                number(b"application stack bytes touched ", top - p);
                exit(42)
            }
            _ => {
                number(b"unexpected system call ", nr);
                exit(2)
            }
        };
        PEAK = PEAK.max(BRK - heap_start() + MAPPED);
        answer
    }
}

// Replace the large boot mappings with 4 KiB pages. The runtime expects a
// process entry stack and an ELF auxiliary vector before it initializes TLS.
#[unsafe(no_mangle)]
unsafe extern "C" fn start_runtime() -> ! {
    unsafe {
        BRK = heap_start();
        if BRK >= MAP_START {
            exit(3);
        }
        // PVH starts at physical zero. The EFI loader maps our contiguous
        // allocation at virtual zero. Preserve that offset on every remap.
        PHYSICAL_BASE = pd[0] & !((2 << 20) - 1);
        for page in (PAGE..RAM).step_by(PAGE) {
            if !(MAP_START..MAP_END).contains(&page) {
                entry(page).write_volatile((PHYSICAL_BASE + page) | 3);
            }
        }
        entry(&raw const app_stack as usize - PAGE).write_volatile(0);
        for i in 0..TABLES {
            pd[i] = (PHYSICAL_BASE + entry(i * 512 * PAGE) as usize) | 3;
        }
        for i in TABLES..512 {
            (&raw mut pd[i]).write_volatile(0);
        }
        asm!("mov rax, cr3", "mov cr3, rax", "mov rax, cr0", "bts rax, 16", "mov cr0, rax", out("rax") _);

        // Exercise the allocator fallback even when the heap has room to grow.
        assert_eq!(host_call(0, PAGE, 1, 0, 0, 0, 10), -12);
        assert_eq!(entry(0).read_volatile(), 0);
        let base = MAP_START;
        assert_eq!(host_call(0, 2 * PAGE, 0, 0x22, !0, 0, 9), base as isize);
        assert_eq!(map(PAGE, true), (base + 2 * PAGE) as isize);
        assert_eq!(host_call(base + PAGE, PAGE, 3, 0, 0, 0, 10), 0);
        assert_eq!(entry(base).read_volatile() & 1, 0);
        assert_eq!(((base + PAGE) as *const u64).read_volatile(), 0);
        assert_eq!(host_call(base, 3 * PAGE, 0, 0, 0, 0, 11), 0);
        assert!(MAPPED == 0 && entry(base).read_volatile() == 0);
        PEAK = 0;

        let top = &raw const app_top as usize;
        for p in (&raw const app_stack as usize)..top {
            (p as *mut u8).write_volatile(0xa5);
        }
        let stack = (top - 256) as *mut usize;
        let mut cursor = stack;
        let mut push = |word| {
            cursor.write_volatile(word);
            cursor = cursor.add(1);
        };
        let argv0 = c"sigmal".as_ptr() as usize;
        push(1);
        push(argv0);
        push(0);
        push(0);
        // The auxiliary vector describes this ELF64 image, the page size,
        // entry point, test cookie, executable name, and clock tick rate.
        let header = &raw const __ehdr_start as *const u8;
        push(3);
        push(header as usize + header.add(32).cast::<usize>().read_unaligned()); // AT_PHDR
        push(4);
        push(56);
        push(5);
        push(header.add(56).cast::<u16>().read_unaligned() as usize);
        push(6);
        push(PAGE);
        push(9);
        push(_start as *const () as usize);
        push(23);
        push(0);
        push(25);
        push(b"test-only-cookie".as_ptr() as usize);
        push(31);
        push(argv0);
        push(17);
        push(100);
        push(0);
        push(0);
        asm!("mov rsp, {}", "xor edx, edx", "jmp _start", in(reg) stack, options(noreturn));
    }
}
