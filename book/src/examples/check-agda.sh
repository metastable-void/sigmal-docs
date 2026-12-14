#!/bin/sh
set -eu
unset CDPATH

examples=$(cd -P "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/sigmal-agda.XXXXXXXX")
trap 'rm -rf "$work"' 0
trap 'exit 1' HUP INT TERM
cp "$examples"/*.agda "$work/"
cd -P "$work"
work=$PWD

set -- ./*.agda
set -C
{
    printf '%s\n' '{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality --erasure #-}' 'module CheckFixtures where'
    for source do
        name=${source##*/}
        printf 'import %s\n' "${name%.agda}"
    done
} > CheckFixtures.agda
agda --no-libraries -Werror CheckFixtures.agda
