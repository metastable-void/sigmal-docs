#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
set -eu
work=$(mktemp -d "${TMPDIR:-/tmp}/sigmal-eval.XXXXXXXX")
trap 'rm -rf "$work"' 0
trap 'exit 1' HUP INT TERM
cargo build --locked --offline -p sigmal-c-api
cc=${CC:-cc}
case $(uname -s) in
    Darwin|FreeBSD|NetBSD|OpenBSD) host_libs='-lm -lpthread' ;;
    *) host_libs='-ldl -lm -lpthread' ;;
esac
"$cc" -std=c11 -Wall -Wextra -Werror -I compiler/c-api \
    compiler/tests/eval-program-caller.c \
    "${CARGO_TARGET_DIR:-target}/debug/libsigmal_c_api.a" \
    $host_libs -o "$work/eval-program-caller"
"$work/eval-program-caller"
