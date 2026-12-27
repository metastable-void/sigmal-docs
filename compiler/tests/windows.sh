#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
set -eu
cli=$1
work=$2
llvm_bin=$3

PATH=/nonexistent "$cli" windows-x86_64-exe answer 0 \
    --object "entry=$work/windows-exit.obj" --object "kernel32=$work/kernel32.lib" \
    < book/src/examples/answer.sigmal > "$work/answer.exe"
"$llvm_bin/llvm-readobj" --file-headers --coff-imports --coff-exports \
    "$work/answer.exe" > "$work/windows-info"
grep -Fq 'IMAGE_SUBSYSTEM_WINDOWS_CUI' "$work/windows-info"
grep -Eq 'AddressOfEntryPoint: 0x[1-9A-F]' "$work/windows-info"
grep -Fq 'ExportTableRVA: 0x0' "$work/windows-info"
grep -Fq 'Name: KERNEL32.dll' "$work/windows-info"
grep -Fq 'Symbol: ExitProcess' "$work/windows-info"
test "$(grep -c '^Import {' "$work/windows-info")" -eq 1

source=book/src/examples/windows-process.sigmal
PATH=/nonexistent "$cli" windows-x86_64-exe sigmal_entry '->Unit' \
    --call 'ExitProcess=U32->Unit' --object "kernel32=$work/kernel32.lib" \
    < "$source" > "$work/source-entry.exe"
"$llvm_bin/llvm-readobj" --file-headers --coff-imports --coff-exports \
    "$work/source-entry.exe" > "$work/source-entry-info"
grep -Fq 'IMAGE_SUBSYSTEM_WINDOWS_CUI' "$work/source-entry-info"
grep -Eq 'AddressOfEntryPoint: 0x[1-9A-F]' "$work/source-entry-info"
grep -Fq 'ExportTableRVA: 0x0' "$work/source-entry-info"
grep -Fq 'Name: KERNEL32.dll' "$work/source-entry-info"
grep -Fq 'Symbol: ExitProcess' "$work/source-entry-info"
PATH=/nonexistent "$cli" windows-x86_64-object sigmal_entry '->Unit' \
    --call 'ExitProcess=U32->Unit' < "$source" > "$work/source-entry.obj"
"$llvm_bin/llvm-objdump" --disassemble --reloc "$work/source-entry.obj" \
    > "$work/source-entry-code"
grep -Fq '<sigmal_entry>:' "$work/source-entry-code"
grep -Fq '$0x28, %rsp' "$work/source-entry-code"
grep -Fq '$0x2a, %ecx' "$work/source-entry-code"
grep -Eq 'IMAGE_REL_AMD64_REL32[[:space:]]+ExitProcess' "$work/source-entry-code"
PATH=/nonexistent "$cli" windows-x86_64-exe --link-objects sigmal_entry \
    --object "code=$work/source-entry.obj" --object "kernel32=$work/kernel32.lib" \
    > "$work/source-entry-saved.exe"
cmp "$work/source-entry.exe" "$work/source-entry-saved.exe"

PATH=/nonexistent "$cli" windows-x86_64-object answer 0 \
    < book/src/examples/answer.sigmal > "$work/answer.obj"
PATH=/nonexistent "$cli" windows-x86_64-object evalExpr \
    variant/Lit:U32,Sub:Self+Self,Pick:Bool+Self+U32+Self \
    < book/src/examples/variant-expr.sigmal > "$work/eval-expr.obj"
cmp "$work/variant-expr-c-api-coff.o" "$work/eval-expr.obj"
PATH=/nonexistent "$cli" windows-x86_64-object foldList variant/Nil,Cons:U32+Self \
    < book/src/examples/variant-list-fold.sigmal > "$work/variant-list.obj"
PATH=/nonexistent "$cli" windows-x86_64-object all42 variant/Nil,Cons:U64+Self::Bool \
    < book/src/examples/variant-list-bool.sigmal > "$work/variant-list-bool.obj"
PATH=/nonexistent "$cli" windows-x86_64-object rightPath variant/Leaf:U32,Node:Self+U32+Self \
    < book/src/examples/variant-right-path.sigmal > "$work/variant-right.obj"
PATH=/nonexistent "$cli" windows-x86_64-object choosePath variant/Leaf:U32,Fork:Self+Self+Bool \
    < book/src/examples/variant-choice-tail.sigmal > "$work/variant-choice-tail.obj"
PATH=/nonexistent "$cli" windows-x86_64-object chooseBool variant/Leaf:Bool,Fork:Self+Self+Bool::Bool \
    < book/src/examples/variant-choice-bool.sigmal > "$work/variant-choice-bool.obj"
PATH=/nonexistent "$cli" windows-x86_64-object searchTree variant/Leaf:U32,Fork:Self+U32+Self::Bool/1 \
    < book/src/examples/variant-runtime-key.sigmal > "$work/variant-runtime-key.obj"
PATH=/nonexistent "$cli" windows-x86_64-object keyedFold variant/Leaf:U32,Fork:Self+U32+Self::U32/1 \
    < book/src/examples/variant-keyed-fold.sigmal > "$work/variant-keyed-fold.obj"
for name in foldList all42 rightPath choosePath chooseBool searchTree keyedFold; do
    case $name in
        foldList) object="$work/variant-list.obj" ;;
        all42) object="$work/variant-list-bool.obj" ;;
        rightPath) object="$work/variant-right.obj" ;;
        choosePath) object="$work/variant-choice-tail.obj" ;;
        chooseBool) object="$work/variant-choice-bool.obj" ;;
        searchTree) object="$work/variant-runtime-key.obj" ;;
        keyedFold) object="$work/variant-keyed-fold.obj" ;;
    esac
    "$llvm_bin/llvm-nm" -u "$object" > "$work/$name-undefined"
    test ! -s "$work/$name-undefined"
    PATH=/nonexistent "$cli" windows-x86_64 --link-objects "$name" \
        --object "code=$object" > "$work/$name.dll"
    "$llvm_bin/llvm-readobj" --coff-imports --coff-exports \
        "$work/$name.dll" > "$work/$name-info"
    grep -Fq "Name: $name" "$work/$name-info"
    test "$(grep -c '^Import {' "$work/$name-info")" -eq 0
done
PATH=/nonexistent "$cli" windows-x86_64-object mapExpr \
    variant-result/Lit:U32,Sub:Self+Self,Pick:Bool+Self+U32+Self \
    < book/src/examples/variant-map.sigmal > "$work/map-expr.obj"
cmp "$work/variant-map-c-api-coff.o" "$work/map-expr.obj"
PATH=/nonexistent "$cli" windows-x86_64-object toChain \
    'variant-map/Leaf:U32,Wrap:Self::Item:U32+Self,Nil,Spare' \
    < book/src/examples/variant-cross-family.sigmal > "$work/to-chain.obj"
cmp "$work/variant-cross-c-api-coff.o" "$work/to-chain.obj"
PATH=/nonexistent "$cli" windows-x86_64-object isZero \
    'variant-map/Leaf:U32,Flag:Bool,Wrap:Self::True,False' \
    < book/src/examples/variant-computed-bool.sigmal > "$work/is-zero.obj"
cmp "$work/variant-bool-c-api-coff.o" "$work/is-zero.obj"
for entry in 'plus1:runtimePlus1:Nat->Nat' \
             'nested-product:runtimeNestedProduct:Nat,Nat->Nat' \
             'constant300:runtimeConstant300:Nat->Nat' \
             'two-constant:runtimeConstantTwo:Nat,Nat->Nat'; do
    kind=${entry%%:*}
    rest=${entry#*:}
    name=${rest%%:*}
    signature=${rest#*:}
    PATH=/nonexistent "$cli" windows-x86_64-object "$name" "$signature" \
        < "book/src/examples/runtime-nat-$kind.sigmal" > "$work/nat-$kind.obj"
    "$llvm_bin/llvm-nm" -u "$work/nat-$kind.obj" > "$work/nat-$kind-undefined"
    test ! -s "$work/nat-$kind-undefined"
    PATH=/nonexistent "$cli" windows-x86_64 --link-objects "$name" \
        --object "code=$work/nat-$kind.obj" > "$work/nat-$kind.dll"
    "$llvm_bin/llvm-readobj" --coff-imports --coff-exports \
        "$work/nat-$kind.dll" > "$work/nat-$kind-info"
    grep -Fq "Name: $name" "$work/nat-$kind-info"
    test "$(grep -c '^Import {' "$work/nat-$kind-info")" -eq 0
done
cmp "$work/runtime-nat-c-api-coff.o" "$work/nat-plus1.obj"
PATH=/nonexistent "$cli" windows-x86_64-object runtimeLeft 'Nat,Nat->Nat' \
    < book/src/examples/runtime-nat-left.sigmal > "$work/nat-left.obj"
cmp "$work/runtime-nat2-c-api-coff.o" "$work/nat-left.obj"
for entry in 'escape:list-byte-escape:list' \
             'copyBytes:list-byte-identity:list' \
             'filterSuffix:list-byte-filter-suffix:list' \
             'tidy:list-byte-tidy:list' \
             'mix:list-byte-state-fold:list' \
             'keyed:list-byte-keyed:list/2' \
             'five:list-byte-five-words:list/5'; do
    name=${entry%%:*}
    rest=${entry#*:}
    source=${rest%%:*}
    kind=${rest##*:}
    PATH=/nonexistent "$cli" windows-x86_64-object "$name" "$kind" \
        < "book/src/examples/$source.sigmal" > "$work/list-$name.obj"
    "$llvm_bin/llvm-nm" -u "$work/list-$name.obj" > "$work/list-$name-undefined"
    test ! -s "$work/list-$name-undefined"
done
test -f "$work/list-copy-c-api-coff.o"
"$llvm_bin/llvm-nm" -u "$work/list-copy-c-api-coff.o" > "$work/list-copy-undefined"
test ! -s "$work/list-copy-undefined"
for name in escape copy keyed five; do
    case $name in
        escape) object="$work/list-escape.obj" ;;
        copy) object="$work/list-copy-c-api-coff.o" ;;
        keyed) object="$work/list-keyed.obj" ;;
        five) object="$work/list-five.obj" ;;
    esac
    PATH=/nonexistent "$cli" windows-x86_64 --link-objects "$name" \
        --object "code=$object" > "$work/list-$name.dll"
    "$llvm_bin/llvm-readobj" --coff-imports --coff-exports \
        "$work/list-$name.dll" > "$work/list-$name-info"
    grep -Fq "Name: $name" "$work/list-$name-info"
    test "$(grep -c '^Import {' "$work/list-$name-info")" -eq 0
done
PATH=/nonexistent "$cli" windows-x86_64 --link-objects evalExpr \
    --object "code=$work/eval-expr.obj" > "$work/eval-expr.dll"
PATH=/nonexistent "$cli" windows-x86_64 --link-objects evalExpr \
    --object "code=$work/variant-expr-c-api-coff.o" > "$work/eval-expr-c-api.dll"
PATH=/nonexistent "$cli" windows-x86_64 --link-objects mapExpr \
    --object "code=$work/variant-map-c-api-coff.o" > "$work/map-expr-c-api.dll"
PATH=/nonexistent "$cli" windows-x86_64 --link-objects toChain \
    --object "code=$work/variant-cross-c-api-coff.o" > "$work/to-chain-c-api.dll"
PATH=/nonexistent "$cli" windows-x86_64 --link-objects isZero \
    --object "code=$work/variant-bool-c-api-coff.o" > "$work/is-zero-c-api.dll"
PATH=/nonexistent "$cli" windows-x86_64 --link-objects bumpNat \
    --object "code=$work/variant-nat-c-api-coff.o" > "$work/bump-nat-c-api.dll"
"$llvm_bin/llvm-readobj" --file-headers --coff-imports --coff-exports \
    "$work/eval-expr.dll" > "$work/eval-expr-info"
grep -Fq 'Name: evalExpr' "$work/eval-expr-info"
test "$(grep -c '^Import {' "$work/eval-expr-info")" -eq 0
PATH=/nonexistent "$cli" windows-x86_64-exe --link-objects answer \
    --object "code=$work/answer.obj" --object "entry=$work/windows-exit.obj" \
    --object "kernel32=$work/kernel32.lib" > "$work/saved.exe"
cmp "$work/answer.exe" "$work/saved.exe"

"$llvm_bin/llvm-ar" --format=gnu rcs "$work/entry-gnu.a" "$work/windows-exit.obj"
PATH=/nonexistent "$cli" windows-x86_64-exe answer 0 \
    --object "entry=$work/entry-gnu.a" --object "kernel32=$work/kernel32.lib" \
    < book/src/examples/answer.sigmal > "$work/gnu.exe"
"$llvm_bin/llvm-readobj" --coff-imports "$work/gnu.exe" > "$work/gnu-info"
grep -Fq 'Symbol: ExitProcess' "$work/gnu-info"

if PATH=/nonexistent "$cli" windows-x86_64-exe answer 0 \
    --object "entry=$work/windows-exit.obj" \
    < book/src/examples/answer.sigmal > "$work/rejected.exe" 2> "$work/windows-error"; then
    exit 1
fi
test ! -s "$work/rejected.exe"
grep -Fq 'ExitProcess' "$work/windows-error"

"$llvm_bin/llvm-dlltool" -m i386 -d "$work/windows-inputs/kernel32.def" \
    -l "$work/wrong-kernel32.lib"
if PATH=/nonexistent "$cli" windows-x86_64-exe answer 0 \
    --object "entry=$work/windows-exit.obj" --object "kernel32=$work/kernel32.lib" \
    --object "unused=$work/wrong-kernel32.lib" \
    < book/src/examples/answer.sigmal > "$work/rejected.exe" 2> "$work/windows-error"; then
    exit 1
fi
test ! -s "$work/rejected.exe"
grep -Fq 'COFF archive contains a non-x86-64 member' "$work/windows-error"
echo 'Checked Sigmal and C Windows entries with indexed COFF and GNU archives.'
