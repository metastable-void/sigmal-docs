#!/bin/sh
set -eu

[ "$#" -eq 2 ] || { printf 'usage: %s FIXTURE OUTPUT_DIR\n' "$0" >&2; exit 2; }
fixture=$1
output=$2
mkdir -p "$output"

sed -n '/^;--- sigmal-status[.]h$/,/^;--- sigmal-artifact[.]h$/{ /^;--- /d; p; }' "$fixture" > "$output/sigmal-status.h"
sed -n '/^;--- sigmal-artifact[.]h$/,/^;--- row[.]h$/{ /^;--- /d; p; }' "$fixture" > "$output/sigmal-artifact.h"
sed -n '/^;--- row[.]h$/,/^;--- row[.]c$/{ /^;--- /d; p; }' "$fixture" > "$output/row.h"
sed -n '/^;--- row[.]c$/,/^;--- owned[.]c$/{ /^;--- /d; p; }' "$fixture" > "$output/row.c"
