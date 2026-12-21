# SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
# Compare against a static CLI built with the kernel's LLVM toolchain.
case $#:${1-} in
    0:) host=x86_64-unknown-linux-gnu ;;
    1:--musl) host=x86_64-unknown-linux-musl ;;
    *) echo "usage: sh $0 [--musl]" >&2; exit 2 ;;
esac
target_dir=${CARGO_TARGET_DIR:-target}
cli=$target_dir/$host/release/sigmalc
guest_image=$target_dir/x86_64-unknown-none/release/sigmal-kernel
if [ "${SIGMAL_GUEST_TARGET-both}" != both ]; then guest_image=$guest_image-$SIGMAL_GUEST_TARGET; fi
if [ "${SIGMAL_GUEST_RAM_MIB-128}" != 128 ]; then guest_image=$guest_image-${SIGMAL_GUEST_RAM_MIB}M; fi
