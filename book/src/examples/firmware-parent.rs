#![no_std]
#![no_main]

use core::{arch::asm, ptr::null_mut};
use r_efi::efi;

// Check the x64 offsets used by the two Sigmal startup adapters.
const _: () = {
    use core::mem::offset_of;
    assert!(offset_of!(efi::SystemTable, hdr.signature) == 0);
    assert!(offset_of!(efi::SystemTable, hdr.header_size) == 12);
    assert!(offset_of!(efi::SystemTable, con_out) == 64);
    assert!(offset_of!(efi::protocols::simple_text_output::Protocol, output_string) == 8);
};

static CHILD: &[u8] = include_bytes!("child.efi");
static INVALID: [u8; 512] = [0; 512];

// The QEMU test machine grants this port to the isa-debug-exit device.
fn report(code: u32) -> ! {
    unsafe { asm!("out dx, eax", in("dx") 0xf4u16, in("eax") code, options(nomem, nostack)) }
    loop {
        core::hint::spin_loop();
    }
}

fn load(
    services: &efi::BootServices,
    parent: efi::Handle,
    bytes: &[u8],
) -> Result<efi::Handle, efi::Status> {
    let mut image = null_mut();
    let status = (services.load_image)(
        efi::Boolean::FALSE,
        parent,
        null_mut(),
        bytes.as_ptr().cast_mut().cast(),
        bytes.len(),
        &mut image,
    );
    if status == efi::Status::SUCCESS {
        if image.is_null() {
            report(10);
        }
        return Ok(image);
    }
    if status == efi::Status::SECURITY_VIOLATION
        && (image.is_null() || (services.unload_image)(image) != efi::Status::SUCCESS)
    {
        report(11);
    }
    Err(status)
}

#[unsafe(no_mangle)]
pub unsafe extern "efiapi" fn efi_main(
    parent: efi::Handle,
    table: *const efi::SystemTable,
) -> efi::Status {
    if parent.is_null() || table.is_null() {
        report(10);
    }
    let services = unsafe { &*(*table).boot_services };
    let Ok(image) = load(services, parent, CHILD) else {
        report(11);
    };
    let mut size = 0;
    let status = (services.start_image)(image, &mut size, null_mut());
    let expected = if cfg!(console_child) {
        efi::Status::SUCCESS
    } else {
        efi::Status::ABORTED
    };
    if status != expected {
        report(12);
    }

    match load(services, parent, &INVALID) {
        Err(efi::Status::LOAD_ERROR | efi::Status::UNSUPPORTED) => report(42),
        Ok(unexpected) => {
            (services.unload_image)(unexpected);
            report(13);
        }
        Err(_) => report(13),
    }
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    report(15)
}
