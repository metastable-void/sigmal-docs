#!/bin/sh
set -eu
unset CDPATH

examples=$(cd -P "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/sigmal-rust.XXXXXXXX")
trap 'rm -rf "$work"' 0
trap 'exit 1' HUP INT TERM
cd -P "$work"
work=$PWD

sh "$examples/extract-row-fixture.sh" "$examples/hosted-memory-link.txt" parts
"${CC:-cc}" -std=c99 -O2 -c parts/row.c -o row.o
"${CC:-cc}" -std=c11 -O2 -c "$examples/check-reader-location.c" -o reader.o

grep -Fl '#[test]' "$examples"/*.rs > tests
while IFS= read -r source; do
    # proof-package.rs runs these module tests with its own.
    case ${source##*/} in proof-sites.rs) continue ;; esac
    printf '%s\n' "${source##*/}"
    set -- --edition=2021
    case ${source##*/} in
        aligned-slots.rs|decimal-boundaries.rs|selected-owner.rs) set -- --edition=2024 ;;
        complex-magnitude.rs|software-root.rs) set -- --edition=2024 -O ;;
        borrowed-delivery.rs) set -- --edition=2024 -C link-arg=row.o ;;
        read-identity.rs) set -- "$@" --cfg c_reader_test -C link-arg=reader.o ;;
    esac
    rustc "$@" -Dwarnings --test "$source" -o check
    ./check </dev/null
done < tests
