#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
# Run from any directory on an x86-64 Linux host with 1 GiB of scratch.
set -eu
case "$(uname -s):$(uname -m)" in
    Linux:x86_64) ;;
    *) printf '%s\n' 'full token seed gate requires x86-64 Linux' >&2; exit 2 ;;
esac
repo=$(CDPATH= cd "$(dirname "$0")/.." && pwd)
cd "$repo"
work=$(mktemp -d "${TMPDIR:-/tmp}/sigmal-full-seed.XXXXXXXX")
trap 'rm -rf "$work"' 0
trap 'exit 1' HUP INT TERM
if [ -z "${SIGMALC:-}" ]; then
    cargo build --locked --offline -p sigmal --features cli
fi
cargo test --locked --offline -p sigmal --lib \
    lexer::tests::sigmal_token_seed_matches_ascii_syntax -- --exact
cli=${SIGMALC:-${CARGO_TARGET_DIR:-target}/debug/sigmalc}
llc=${LLC:-llc-20}
cc=${CC:-cc}
"$cli" x86_64-ir rootSourceCheck program/1 \
    --check-steps 500000000 --check-nodes 10000000 \
    --unit sourceRootValue=book/src/examples/program-source-check-root-value.sigmal \
    --unit sourceCheckDependentCore=book/src/examples/program-source-check-dependent-core.sigmal \
    --unit sourceCheckCore=book/src/examples/program-source-check-core.sigmal \
    --unit dependentKernel=book/src/examples/program-dependent-kernel.sigmal \
    --unit unitResolve=book/src/examples/program-unit-resolve.sigmal \
    --unit unitResolveCore=book/src/examples/program-unit-resolve-core.sigmal \
    --unit tokenSeed=book/src/examples/program-token-seed.sigmal \
    --unit itemParse=book/src/examples/program-item-parse.sigmal \
    < book/src/examples/program-source-check-root.sigmal \
    > "$work/root.ll"
"$llc" -O0 -relocation-model=pic -filetype=obj \
    -o "$work/root.o" "$work/root.ll"
"$cc" -O2 -std=c11 -Wall -Wextra -Werror \
    compiler/tests/program-full-token-seed-source-caller.c \
    "$work/root.o" -o "$work/source-caller"
for boundary in Bytes isName; do
    if ! grep -q "^$boundary = " book/src/examples/program-unit-resolve-core.sigmal; then
        printf '%s\n' "resolver prefix boundary $boundary is missing" >&2
        exit 1
    fi
done
cat > "$work/resolver-prefix.sigmal" <<'SIGMAL'
&{ Bool; List; Nat; Option; Result; } = .seed.core;
&{ U8; U32; U64; bitOr64; eqWord8; eqWord64; lowByte; lowWord;
   ltWord64; shiftLeft64; shiftRight64; wrapAdd64; wrapSub;
   widen; widenWord; } =
    .seed.machine;
SIGMAL
if ! grep -q '^pred = ' book/src/examples/selfhost-word-nat-root-source.sigmal ||
   ! grep -q '^wordNat = ' book/src/examples/selfhost-word-nat-root-source.sigmal; then
    printf '%s\n' 'word-to-Nat source boundary is missing' >&2
    exit 1
fi
sed -n '/^pred = /,/^wordNat = /{ /^wordNat = /d; p; }' \
    book/src/examples/selfhost-word-nat-root-source.sigmal \
    >> "$work/resolver-prefix.sigmal"
# DECISION(2027-01-02): Keep the U64 entry in the resolver gate. Why: both converters share checked helpers without changing the parser's U32 fixture or its item count. Rejected: adding U64 to the U32 fixture (it expands an unrelated retained parser gate).
cat >> "$work/resolver-prefix.sigmal" <<'SIGMAL'
wordNat64 = \ (w : U64) -> Nat = {
    steps = ^ eqWord64 w 0 { True => 0; False => 64; };
    r = swap (&{ n = 0; w = w; }) steps;
    r.n
};
SIGMAL
converter_sites=$(sed -n \
    '/^Bytes =/,/^isName =/{ /^isName =/d; p; }' \
    book/src/examples/program-unit-resolve-core.sigmal |
    grep -Fc '.std.low.convert.u64.nat' || :)
if [ "$converter_sites" -ne 4 ]; then
    printf '%s\n' 'resolver prefix needs exactly four U64 converter calls' >&2
    exit 1
fi
sed -n '/^Bytes =/,/^isName =/{ /^isName =/d; p; }' \
    book/src/examples/program-unit-resolve-core.sigmal |
    sed 's/\.std\.low\.convert\.u64\.nat/wordNat64/' \
    >> "$work/resolver-prefix.sigmal"
if ! grep -Fq 'drop (wordNat64 entry.size) entry.text' \
    "$work/resolver-prefix.sigmal" || \
    ! grep -Fq 'sameBytes (wordNat64 first.size)' \
    "$work/resolver-prefix.sigmal" || \
    ! grep -Fq 'skip (wordNat64 (sub64 first base)) source' \
    "$work/resolver-prefix.sigmal" || \
    ! grep -Fq 'sameBytes (wordNat64 count) text name.text' \
    "$work/resolver-prefix.sigmal" || \
    grep -Fq '.std.low.convert.u64.nat' "$work/resolver-prefix.sigmal"; then
    printf '%s\n' 'resolver U64 conversion was not replaced' >&2
    exit 1
fi
printf '%s\n' \
    '&{ append = append; flatten = flatten; read64 = read64; token = token; octet = octet; u64 = u64; record = record; encode = encode; reverse = reverse; error = error; sourceLength = sourceLength; length = length; drop = drop; skip = skip; sameBytes = sameBytes; wordNat64 = wordNat64; validExternal = validExternal; validExternals = validExternals; sameExternal = sameExternal; duplicateExternal = duplicateExternal; duplicateExternals = duplicateExternals; externalFault = externalFault; valid = valid; sub64 = sub64; at = at; find = find; lookup = lookup; }' \
    >> "$work/resolver-prefix.sigmal"
"$work/source-caller" < "$work/resolver-prefix.sigmal" \
    > "$work/resolver-prefix.cbor"
sed '$d' "$work/resolver-prefix.sigmal" \
    > "$work/resolver-prefix-proof.sigmal"
cat >> "$work/resolver-prefix-proof.sigmal" <<'SIGMAL'
checked = .p;
Same = \ (A : $ { 0 }) (x : A) (y : A) -> $ { 0 } = #{
    Refl : Same A x x;
};
one = cons 1 (cons 3 nil);
two = cons 2 (cons 4 nil);
tail = cons 5 nil;
parts = chunk one (chunk two noChunks);
appendProof : Same Bytes (checked.append one two)
    (cons 1 (cons 3 (cons 2 (cons 4 nil)))) =
    Same.Refl Bytes (cons 1 (cons 3 (cons 2 (cons 4 nil))));
flattenProof : Same Bytes (checked.flatten parts tail)
    (cons 2 (cons 4 (cons 1 (cons 3 (cons 5 nil))))) =
    Same.Refl Bytes (cons 2 (cons 4 (cons 1 (cons 3 (cons 5 nil)))));
startWord = 0x1020304050607080 : U64;
endWord = 0x8070605040302010 : U64;
sample = &{ kind = 7 : U8; first = startWord; end = endWord; };
other = &{ kind = 8 : U8; first = endWord; end = startWord; };
encodeStepProof : Same Bytes
    (checked.encode (row sample (row other empty)) tail)
    (record 7 startWord endWord (checked.encode (row other empty) tail)) =
    Same.Refl Bytes
        (record 7 startWord endWord (checked.encode (row other empty) tail));
encodeLeafProof : Same Bytes (checked.encode (row other empty) tail)
    (record 8 endWord startWord tail) =
    Same.Refl Bytes (record 8 endWord startWord tail);
read64Proof : Same (Nat -> U64 -> U64 -> Bytes -> Option Word)
    checked.read64 read64 =
    Same.Refl (Nat -> U64 -> U64 -> Bytes -> Option Word) read64;
tokenProof : Same (Bytes -> Option Token) checked.token token =
    Same.Refl (Bytes -> Option Token) token;
reverseProof : Same (Rows -> Rows -> Rows) checked.reverse reverse =
    Same.Refl (Rows -> Rows -> Rows) reverse;
errorProof : Same (U8 -> Result Bytes Bytes) checked.error error =
    Same.Refl (U8 -> Result Bytes Bytes) error;
octetProof : Same (U64 -> U64 -> U8) checked.octet octet =
    Same.Refl (U64 -> U64 -> U8) octet;
u64Proof : Same (U64 -> Bytes -> Bytes) checked.u64 u64 =
    Same.Refl (U64 -> Bytes -> Bytes) u64;
recordProof : Same (U8 -> U64 -> U64 -> Bytes -> Bytes)
    checked.record record =
    Same.Refl (U8 -> U64 -> U64 -> Bytes -> Bytes) record;
sourceLengthProof : Same (Bytes -> U64) checked.sourceLength sourceLength =
    Same.Refl (Bytes -> U64) sourceLength;
lengthProof : Same (Bytes -> Nat) checked.length length =
    Same.Refl (Bytes -> Nat) length;
dropProof : Same (Nat -> Bytes -> Option Bytes) checked.drop drop =
    Same.Refl (Nat -> Bytes -> Option Bytes) drop;
skipProof : Same (Nat -> Bytes -> Bytes) checked.skip skip =
    Same.Refl (Nat -> Bytes -> Bytes) skip;
pair = cons 9 (cons 4 nil);
sourceLengthTwo : Same U64 (checked.sourceLength pair) (2 : U64) =
    Same.Refl U64 (2 : U64);
lengthTwo : Same Nat (checked.length pair) 2 =
    Same.Refl Nat 2;
dropOne : Same (Option Bytes) (checked.drop 1 pair)
    (Option.Some Bytes (cons 4 nil)) =
    Same.Refl (Option Bytes) (Option.Some Bytes (cons 4 nil));
skipOne : Same Bytes (checked.skip 1 pair) (cons 4 nil) =
    Same.Refl Bytes (cons 4 nil);
triple = cons 9 (cons 4 (cons 7 nil));
dropZero : Same (Option Bytes) (checked.drop 0 nil)
    (Option.Some Bytes nil) =
    Same.Refl (Option Bytes) (Option.Some Bytes nil);
dropTwo : Same (Option Bytes) (checked.drop 2 pair)
    (Option.Some Bytes nil) =
    Same.Refl (Option Bytes) (Option.Some Bytes nil);
dropPast : Same (Option Bytes) (checked.drop 3 pair)
    (Option.None Bytes) =
    Same.Refl (Option Bytes) (Option.None Bytes);
skipTwo : Same Bytes (checked.skip 2 triple) (cons 7 nil) =
    Same.Refl Bytes (cons 7 nil);
skipPast : Same Bytes (checked.skip 3 pair) nil =
    Same.Refl Bytes nil;
sameBytesProof : Same (Nat -> Bytes -> Bytes -> Bool)
    checked.sameBytes sameBytes =
    Same.Refl (Nat -> Bytes -> Bytes -> Bool) sameBytes;
copy = cons 9 (cons 4 (cons 7 nil));
otherBytes = cons 9 (cons 5 nil);
samePrefix : Same Bool (checked.sameBytes 2 pair copy) Bool.True =
    Same.Refl Bool Bool.True;
changed : Same Bool (checked.sameBytes 2 pair otherBytes) Bool.False =
    Same.Refl Bool Bool.False;
short : Same Bool (checked.sameBytes 3 pair copy) Bool.False =
    Same.Refl Bool Bool.False;
shortSecond : Same Bool (checked.sameBytes 1 (cons 95 nil) nil)
    Bool.False = Same.Refl Bool Bool.False;
tailChanged = cons 9 (cons 4 (cons 8 nil));
tailsIgnored : Same Bool (checked.sameBytes 2 copy tailChanged) Bool.True =
    Same.Refl Bool Bool.True;
zero : Same Bool (checked.sameBytes 0 nil pair) Bool.True =
    Same.Refl Bool Bool.True;
encodeStepProof
SIGMAL
"$cli" check --unit seed=book/src/examples/selfhost-bool-root.sigmal \
    --portable "p=$work/resolver-prefix.cbor" \
    --check-steps 500000000 --check-nodes 10000000 \
    < "$work/resolver-prefix-proof.sigmal"
sed 's/flatten rest (append part tail)/flatten rest tail/' \
    "$work/resolver-prefix.sigmal" \
    > "$work/resolver-prefix-wrong.sigmal"
if cmp -s "$work/resolver-prefix.sigmal" \
    "$work/resolver-prefix-wrong.sigmal"; then
    printf '%s\n' 'resolver prefix mutation missed its target' >&2
    exit 1
fi
"$work/source-caller" < "$work/resolver-prefix-wrong.sigmal" \
    > "$work/resolver-prefix-wrong.cbor"
if "$cli" check --unit seed=book/src/examples/selfhost-bool-root.sigmal \
    --portable "p=$work/resolver-prefix-wrong.cbor" \
    --check-steps 500000000 --check-nodes 10000000 \
    < "$work/resolver-prefix-proof.sigmal" \
    > /dev/null 2> "$work/resolver-prefix-wrong.err"; then
    printf '%s\n' 'wrong resolver prefix was accepted' >&2
    exit 1
fi
proof_line=$(grep -n '^flattenProof :' \
    "$work/resolver-prefix-proof.sigmal" | cut -d: -f1)
proof_line=$((proof_line + 2))
if ! grep -Fq "<stdin>:$proof_line:" \
    "$work/resolver-prefix-wrong.err" || \
    ! grep -Fq 'expression does not have the expected type' \
        "$work/resolver-prefix-wrong.err"; then
    cat "$work/resolver-prefix-wrong.err" >&2
    printf '%s\n' 'wrong resolver prefix failed for another reason' >&2
    exit 1
fi
sed -n '1,/^isName =/{ /^isName =/d; p; }' \
    book/src/examples/program-unit-resolve-core.sigmal \
    > "$work/resolver-valid-conversion.sigmal"
cat >> "$work/resolver-valid-conversion.sigmal" <<'SIGMAL'
checked = .p;
Same = \ (A : $ { 0 }) (x : A) (y : A) -> $ { 0 } = #{
    Refl : Same A x x;
};
wordProof : Same (U64 -> Nat) checked.wordNat64
    (.std.low.convert.u64.nat) =
    Same.Refl (U64 -> Nat) checked.wordNat64;
validProof : Same (External -> Bool) checked.validExternal validExternal =
    Same.Refl (External -> Bool) checked.validExternal;
validExternalsProof : Same (Externals -> Bool -> Bool)
    checked.validExternals validExternals =
    Same.Refl (Externals -> Bool -> Bool) checked.validExternals;
sameExternalProof : Same (External -> External -> Bool)
    checked.sameExternal sameExternal =
    Same.Refl (External -> External -> Bool) checked.sameExternal;
duplicateExternalProof : Same (External -> Externals -> Bool)
    checked.duplicateExternal duplicateExternal =
    Same.Refl (External -> Externals -> Bool) checked.duplicateExternal;
duplicateExternalsProof : Same (Externals -> Bool)
    checked.duplicateExternals duplicateExternals =
    Same.Refl (Externals -> Bool) checked.duplicateExternals;
externalFaultProof : Same (Externals -> Bool -> U8)
    checked.externalFault externalFault =
    Same.Refl (Externals -> Bool -> U8) checked.externalFault;
validSpanProof : Same (U64 -> U64 -> U64 -> U64 -> Bool)
    checked.valid valid =
    Same.Refl (U64 -> U64 -> U64 -> U64 -> Bool) checked.valid;
sub64Proof : Same (U64 -> U64 -> U64) checked.sub64 sub64 =
    Same.Refl (U64 -> U64 -> U64) checked.sub64;
atProof : Same (Bytes -> U64 -> U64 -> Bytes) checked.at at =
    Same.Refl (Bytes -> U64 -> U64 -> Bytes) checked.at;
findProof : Same (Bindings -> U64 -> Bytes -> Option U64)
    checked.find find =
    Same.Refl (Bindings -> U64 -> Bytes -> Option U64) checked.find;
lookupProof : Same
    (Bytes -> U64 -> U64 -> U64 -> U64 -> Bindings -> Option U64)
    checked.lookup lookup =
    Same.Refl
        (Bytes -> U64 -> U64 -> U64 -> U64 -> Bindings -> Option U64)
        checked.lookup;
noKeysFalse : Same Bool
    (checked.validExternals noExternals Bool.False) Bool.False =
    Same.Refl Bool Bool.False;
noKeysTrue : Same Bool
    (checked.validExternals noExternals Bool.True) Bool.False =
    Same.Refl Bool Bool.False;
emptyKey = &{ text = nil; size = 0 : U64; };
oneEmpty : Same Bool
    (checked.validExternals (withExternal emptyKey noExternals) Bool.True)
    Bool.True = Same.Refl Bool Bool.True;
oneEmptyFalse : Same Bool
    (checked.validExternals (withExternal emptyKey noExternals) Bool.False)
    Bool.False = Same.Refl Bool Bool.False;
twoEmpty : Same Bool
    (checked.validExternals
        (withExternal emptyKey (withExternal emptyKey noExternals)) Bool.True)
    Bool.False = Same.Refl Bool Bool.False;
tooLarge = &{ text = nil; size = 256 : U64; };
largeRejected : Same Bool
    (checked.validExternals (withExternal tooLarge noExternals) Bool.True)
    Bool.False = Same.Refl Bool Bool.False;
namedKey = &{ text = cons 110 nil; size = 1 : U64; };
validThenEmpty : Same Bool
    (validExternals
        (withExternal namedKey (withExternal emptyKey noExternals)) Bool.True)
    Bool.False = Same.Refl Bool Bool.False;
longKey = &{ text = cons 110 (cons 120 nil); size = 2 : U64; };
differentSizes : Same Bool
    (checked.sameExternal namedKey longKey) Bool.False =
    Same.Refl Bool Bool.False;
prefixKey = &{ text = cons 110 (cons 121 nil); size = 1 : U64; };
samePrefix : Same Bool (sameExternal namedKey prefixKey) Bool.True =
    Same.Refl Bool Bool.True;
differentKey = &{ text = cons 120 nil; size = 1 : U64; };
differentPrefix : Same Bool (sameExternal namedKey differentKey) Bool.False =
    Same.Refl Bool Bool.False;
noDuplicate : Same Bool
    (duplicateExternal emptyKey noExternals) Bool.False =
    Same.Refl Bool Bool.False;
laterDuplicate : Same Bool
    (duplicateExternal emptyKey
        (withExternal namedKey (withExternal emptyKey noExternals)))
    Bool.True = Same.Refl Bool Bool.True;
uniqueList : Same Bool
    (duplicateExternals
        (withExternal emptyKey (withExternal namedKey noExternals)))
    Bool.False = Same.Refl Bool Bool.False;
duplicateList : Same Bool
    (duplicateExternals
        (withExternal emptyKey
            (withExternal namedKey (withExternal emptyKey noExternals))))
    Bool.True = Same.Refl Bool Bool.True;
tailOnlyDuplicate : Same Bool
    (duplicateExternals
        (withExternal longKey
            (withExternal namedKey (withExternal prefixKey noExternals))))
    Bool.True = Same.Refl Bool Bool.True;
emptyAllowed : Same U8
    (checked.externalFault (withExternal emptyKey noExternals) Bool.True)
    (0 : U8) = Same.Refl U8 (0 : U8);
emptyForbidden : Same U8
    (checked.externalFault (withExternal emptyKey noExternals) Bool.False)
    (253 : U8) = Same.Refl U8 (253 : U8);
twoEmptyInvalid : Same U8
    (checked.externalFault
        (withExternal emptyKey (withExternal emptyKey noExternals)) Bool.True)
    (253 : U8) = Same.Refl U8 (253 : U8);
duplicateFault : Same U8
    (externalFault
        (withExternal namedKey (withExternal prefixKey noExternals)) Bool.False)
    (6 : U8) = Same.Refl U8 (6 : U8);
distinctFault : Same U8
    (externalFault
        (withExternal namedKey (withExternal differentKey noExternals)) Bool.False)
    (0 : U8) = Same.Refl U8 (0 : U8);
validSpan : Same Bool (checked.valid 10 14 10 14) Bool.True =
    Same.Refl Bool Bool.True;
emptySpan : Same Bool (checked.valid 10 14 14 14) Bool.True =
    Same.Refl Bool Bool.True;
beforeBase : Same Bool (checked.valid 10 14 9 12) Bool.False =
    Same.Refl Bool Bool.False;
reversedSpan : Same Bool (checked.valid 10 14 13 12) Bool.False =
    Same.Refl Bool Bool.False;
pastEnd : Same Bool (checked.valid 10 14 12 15) Bool.False =
    Same.Refl Bool Bool.False;
sourcePair = cons 65 (cons 66 nil);
sourceTail : Same Bytes (at sourcePair 10 11) (cons 66 nil) =
    Same.Refl Bytes (cons 66 nil);
nameRow = &{ first = 11 : U64; end = 12 : U64;
    text = cons 66 nil; };
found : Same (Option U64)
    (find (binding nameRow noBindings) 1 (cons 66 nil))
    (Option.Some U64 11) = Same.Refl (Option U64) (Option.Some U64 11);
wrongLength = &{ first = 10 : U64; end = 12 : U64;
    text = cons 66 (cons 67 nil); };
lengthMismatch : Same (Option U64)
    (find (binding wrongLength noBindings) 1 (cons 66 nil))
    (Option.None U64) = Same.Refl (Option U64) (Option.None U64);
findLater : Same (Option U64)
    (find (binding wrongLength (binding nameRow noBindings)) 1 (cons 66 nil))
    (Option.Some U64 11) = Same.Refl (Option U64) (Option.Some U64 11);
wrapName = &{ first = 0xffffffffffffffff : U64; end = 0 : U64;
    text = cons 66 nil; };
foundAcrossWrap : Same (Option U64)
    (find (binding wrapName noBindings) 1 (cons 66 nil))
    (Option.Some U64 0xffffffffffffffff) =
    Same.Refl (Option U64) (Option.Some U64 0xffffffffffffffff);
lookedUp : Same (Option U64)
    (lookup sourcePair 10 12 11 12 (binding nameRow noBindings))
    (Option.Some U64 11) = Same.Refl (Option U64) (Option.Some U64 11);
invalidLookup : Same (Option U64)
    (lookup sourcePair 10 12 11 13 (binding nameRow noBindings))
    (Option.None U64) = Same.Refl (Option U64) (Option.None U64);
validProof
SIGMAL
"$cli" check --portable "p=$work/resolver-prefix.cbor" \
    --check-steps 500000000 --check-nodes 10000000 \
    < "$work/resolver-valid-conversion.sigmal"
sed 's/\.std\.low\.convert\.u64\.nat entry.size/.std.low.convert.u64.nat 0/' \
    "$work/resolver-valid-conversion.sigmal" \
    > "$work/resolver-valid-wrong.sigmal"
if cmp -s "$work/resolver-valid-conversion.sigmal" \
    "$work/resolver-valid-wrong.sigmal"; then
    printf '%s\n' 'resolver conversion mutation missed its target' >&2
    exit 1
fi
if "$cli" check --portable "p=$work/resolver-prefix.cbor" \
    --check-steps 500000000 --check-nodes 10000000 \
    < "$work/resolver-valid-wrong.sigmal" \
    > /dev/null 2> "$work/resolver-valid-wrong.err"; then
    printf '%s\n' 'wrong resolver conversion was accepted' >&2
    exit 1
fi
proof_line=$(grep -n '^validProof :' \
    "$work/resolver-valid-conversion.sigmal" | cut -d: -f1)
proof_line=$((proof_line + 1))
if ! grep -Fq "<stdin>:$proof_line:" \
    "$work/resolver-valid-wrong.err" || \
    ! grep -Fq 'expression does not have the expected type' \
        "$work/resolver-valid-wrong.err"; then
    cat "$work/resolver-valid-wrong.err" >&2
    printf '%s\n' 'wrong resolver conversion failed for another reason' >&2
    exit 1
fi
sed 's/validExternals rest Bool.False/validExternals rest allowEmpty/' \
    "$work/resolver-valid-conversion.sigmal" \
    > "$work/resolver-list-wrong.sigmal"
if cmp -s "$work/resolver-valid-conversion.sigmal" \
    "$work/resolver-list-wrong.sigmal"; then
    printf '%s\n' 'resolver external-list mutation missed its target' >&2
    exit 1
fi
if "$cli" check --portable "p=$work/resolver-prefix.cbor" \
    --check-steps 500000000 --check-nodes 10000000 \
    < "$work/resolver-list-wrong.sigmal" \
    > /dev/null 2> "$work/resolver-list-wrong.err"; then
    printf '%s\n' 'wrong resolver external-list function was accepted' >&2
    exit 1
fi
proof_line=$(grep -n '^validExternalsProof :' \
    "$work/resolver-valid-conversion.sigmal" | cut -d: -f1)
proof_line=$((proof_line + 2))
if ! grep -Fq "<stdin>:$proof_line:" \
    "$work/resolver-list-wrong.err" || \
    ! grep -Fq 'expression does not have the expected type' \
        "$work/resolver-list-wrong.err"; then
    cat "$work/resolver-list-wrong.err" >&2
    printf '%s\n' 'wrong resolver external-list function failed elsewhere' >&2
    exit 1
fi
sed 's/\.std\.low\.convert\.u64\.nat first.size/0/' \
    "$work/resolver-valid-conversion.sigmal" \
    > "$work/resolver-same-wrong.sigmal"
if cmp -s "$work/resolver-valid-conversion.sigmal" \
    "$work/resolver-same-wrong.sigmal"; then
    printf '%s\n' 'resolver external-equality mutation missed its target' >&2
    exit 1
fi
if "$cli" check --portable "p=$work/resolver-prefix.cbor" \
    --check-steps 500000000 --check-nodes 10000000 \
    < "$work/resolver-same-wrong.sigmal" \
    > /dev/null 2> "$work/resolver-same-wrong.err"; then
    printf '%s\n' 'wrong resolver external equality was accepted' >&2
    exit 1
fi
proof_line=$(grep -n '^sameExternalProof :' \
    "$work/resolver-valid-conversion.sigmal" | cut -d: -f1)
proof_line=$((proof_line + 2))
if ! grep -Fq "<stdin>:$proof_line:" \
    "$work/resolver-same-wrong.err" || \
    ! grep -Fq 'expression does not have the expected type' \
        "$work/resolver-same-wrong.err"; then
    cat "$work/resolver-same-wrong.err" >&2
    printf '%s\n' 'wrong resolver external equality failed elsewhere' >&2
    exit 1
fi
sed 's/False => duplicateExternals rest;/False => Bool.False;/' \
    "$work/resolver-valid-conversion.sigmal" \
    > "$work/resolver-duplicates-wrong.sigmal"
if cmp -s "$work/resolver-valid-conversion.sigmal" \
    "$work/resolver-duplicates-wrong.sigmal"; then
    printf '%s\n' 'resolver duplicate-list mutation missed its target' >&2
    exit 1
fi
if "$cli" check --portable "p=$work/resolver-prefix.cbor" \
    --check-steps 500000000 --check-nodes 10000000 \
    < "$work/resolver-duplicates-wrong.sigmal" \
    > /dev/null 2> "$work/resolver-duplicates-wrong.err"; then
    printf '%s\n' 'wrong resolver duplicate list was accepted' >&2
    exit 1
fi
proof_line=$(grep -n '^duplicateExternalsProof :' \
    "$work/resolver-valid-conversion.sigmal" | cut -d: -f1)
proof_line=$((proof_line + 2))
if ! grep -Fq "<stdin>:$proof_line:" \
    "$work/resolver-duplicates-wrong.err" || \
    ! grep -Fq 'expression does not have the expected type' \
        "$work/resolver-duplicates-wrong.err"; then
    cat "$work/resolver-duplicates-wrong.err" >&2
    printf '%s\n' 'wrong resolver duplicate list failed elsewhere' >&2
    exit 1
fi
sed 's/True => 6;/True => 0;/' \
    "$work/resolver-valid-conversion.sigmal" \
    > "$work/resolver-fault-wrong.sigmal"
if cmp -s "$work/resolver-valid-conversion.sigmal" \
    "$work/resolver-fault-wrong.sigmal"; then
    printf '%s\n' 'resolver external-fault mutation missed its target' >&2
    exit 1
fi
if "$cli" check --portable "p=$work/resolver-prefix.cbor" \
    --check-steps 500000000 --check-nodes 10000000 \
    < "$work/resolver-fault-wrong.sigmal" \
    > /dev/null 2> "$work/resolver-fault-wrong.err"; then
    printf '%s\n' 'wrong resolver external fault was accepted' >&2
    exit 1
fi
proof_line=$(grep -n '^externalFaultProof :' \
    "$work/resolver-valid-conversion.sigmal" | cut -d: -f1)
proof_line=$((proof_line + 2))
if ! grep -Fq "<stdin>:$proof_line:" \
    "$work/resolver-fault-wrong.err" || \
    ! grep -Fq 'expression does not have the expected type' \
        "$work/resolver-fault-wrong.err"; then
    cat "$work/resolver-fault-wrong.err" >&2
    printf '%s\n' 'wrong resolver external fault failed elsewhere' >&2
    exit 1
fi
sed 's/at source base first/at source base end/' \
    "$work/resolver-valid-conversion.sigmal" \
    > "$work/resolver-lookup-wrong.sigmal"
if cmp -s "$work/resolver-valid-conversion.sigmal" \
    "$work/resolver-lookup-wrong.sigmal"; then
    printf '%s\n' 'resolver lookup mutation missed its target' >&2
    exit 1
fi
if "$cli" check --portable "p=$work/resolver-prefix.cbor" \
    --check-steps 500000000 --check-nodes 10000000 \
    < "$work/resolver-lookup-wrong.sigmal" \
    > /dev/null 2> "$work/resolver-lookup-wrong.err"; then
    printf '%s\n' 'wrong resolver lookup was accepted' >&2
    exit 1
fi
proof_line=$(grep -n '^lookupProof :' \
    "$work/resolver-valid-conversion.sigmal" | cut -d: -f1)
proof_line=$((proof_line + 3))
if ! grep -Fq "<stdin>:$proof_line:" \
    "$work/resolver-lookup-wrong.err" || \
    ! grep -Fq 'expression does not have the expected type' \
        "$work/resolver-lookup-wrong.err"; then
    cat "$work/resolver-lookup-wrong.err" >&2
    printf '%s\n' 'wrong resolver lookup failed elsewhere' >&2
    exit 1
fi
cat > "$work/resolver-sub64-proof.sigmal" <<'SIGMAL'
&{ U32; U64; bitOr64; lowWord; shiftLeft64; shiftRight64;
   wrapAdd64; wrapSub; wrapSub64; widenWord; } = .machine;
SIGMAL
sed -n '/^sub64 =/,/^at =/{ /^at =/d; p; }' \
    book/src/examples/program-unit-resolve-core.sigmal \
    >> "$work/resolver-sub64-proof.sigmal"
cat >> "$work/resolver-sub64-proof.sigmal" <<'SIGMAL'
Same = \ (A : $ { 0 }) (x : A) (y : A) -> $ { 0 } = #{
    Refl : Same A x x;
};
p0 : Same U64 (sub64 0 0) (wrapSub64 0 0) =
    Same.Refl U64 (0 : U64);
p1 : Same U64 (sub64 0 1) (wrapSub64 0 1) =
    Same.Refl U64 (0xffffffffffffffff : U64);
p2 : Same U64 (sub64 0x100000000 1) (wrapSub64 0x100000000 1) =
    Same.Refl U64 (0xffffffff : U64);
p3 : Same U64 (sub64 0xffffffff 0x100000000)
    (wrapSub64 0xffffffff 0x100000000) =
    Same.Refl U64 (0xffffffffffffffff : U64);
p4 : Same U64 (sub64 0 0xffffffffffffffff)
    (wrapSub64 0 0xffffffffffffffff) =
    Same.Refl U64 (1 : U64);
p5 : Same U64 (sub64 0xabcdef0123456789 0xabcdef0123456789)
    (wrapSub64 0xabcdef0123456789 0xabcdef0123456789) =
    Same.Refl U64 (0 : U64);
p5
SIGMAL
"$cli" check --check-steps 500000000 --check-nodes 10000000 \
    < "$work/resolver-sub64-proof.sigmal"
sed '/^sub64 =/,/^};/ s/(0xffffffff : U32)/(0xfffffffe : U32)/g' \
    "$work/resolver-sub64-proof.sigmal" \
    > "$work/resolver-sub64-wrong.sigmal"
if cmp -s "$work/resolver-sub64-proof.sigmal" \
    "$work/resolver-sub64-wrong.sigmal"; then
    printf '%s\n' 'resolver U64 subtraction mutation missed its target' >&2
    exit 1
fi
if "$cli" check --check-steps 500000000 --check-nodes 10000000 \
    < "$work/resolver-sub64-wrong.sigmal" \
    > /dev/null 2> "$work/resolver-sub64-wrong.err"; then
    printf '%s\n' 'wrong resolver U64 subtraction was accepted' >&2
    exit 1
fi
proof_line=$(grep -n '^p0 :' \
    "$work/resolver-sub64-proof.sigmal" | cut -d: -f1)
proof_line=$((proof_line + 1))
if ! grep -Fq "<stdin>:$proof_line:" \
    "$work/resolver-sub64-wrong.err" || \
    ! grep -Fq 'expression does not have the expected type' \
        "$work/resolver-sub64-wrong.err"; then
    cat "$work/resolver-sub64-wrong.err" >&2
    printf '%s\n' 'wrong resolver U64 subtraction failed elsewhere' >&2
    exit 1
fi
"$work/source-caller" \
    < book/src/examples/selfhost-prefixed-numerals-root-source.sigmal \
    > "$work/prefixed-numerals.cbor"
printf '%s' '.p' | "$cli" prove --portable \
    "p=$work/prefixed-numerals.cbor" > "$work/prefixed-replayed.cbor"
"$cli" prove --unit seed=book/src/examples/selfhost-bool-root.sigmal \
    < book/src/examples/selfhost-prefixed-numerals-root-source.sigmal \
    > "$work/prefixed-rust.cbor"
cmp "$work/prefixed-replayed.cbor" "$work/prefixed-rust.cbor"
sed 's/0x2a/0x10000000000000000/' \
    book/src/examples/selfhost-prefixed-numerals-root-source.sigmal \
    > "$work/prefixed-too-wide.sigmal"
if "$work/source-caller" < "$work/prefixed-too-wide.sigmal" \
    > /dev/null 2> "$work/prefixed-too-wide.err"; then
    printf '%s\n' 'out-of-range prefixed U8 literal was accepted' >&2
    exit 1
fi
if ! grep -Fq 'status 4, code 2' "$work/prefixed-too-wide.err"; then
    cat "$work/prefixed-too-wide.err" >&2
    exit 1
fi
# DECISION(2027-01-02): Check the ordinary word-to-Nat function before using it in the parser proof. Why: a fabricated import or new primitive would bypass the language feature being bootstrapped.
"$work/source-caller" \
    < book/src/examples/selfhost-word-nat-root-source.sigmal \
    > "$work/word-nat.cbor"
printf '%s' '.p' | "$cli" prove --portable \
    "p=$work/word-nat.cbor" > "$work/word-nat-replayed.cbor"
"$cli" prove --unit seed=book/src/examples/selfhost-bool-root.sigmal \
    < book/src/examples/selfhost-word-nat-root-source.sigmal \
    > "$work/word-nat-rust.cbor"
cmp "$work/word-nat-replayed.cbor" "$work/word-nat-rust.cbor"
"$cli" check --portable "p=$work/word-nat.cbor" \
    < book/src/examples/selfhost-word-nat-conversion.sigmal
sed 's/True => 0; False => 64;/True => 0; False => 63;/' \
    book/src/examples/selfhost-word-nat-root-source.sigmal \
    > "$work/word-nat-wrong.sigmal"
if cmp -s book/src/examples/selfhost-word-nat-root-source.sigmal \
    "$work/word-nat-wrong.sigmal"; then
    printf '%s\n' 'word-to-Nat mutation missed its target' >&2
    exit 1
fi
"$cli" prove --unit seed=book/src/examples/selfhost-bool-root.sigmal \
    < "$work/word-nat-wrong.sigmal" \
    > "$work/word-nat-wrong.cbor"
if "$cli" check --portable "p=$work/word-nat-wrong.cbor" \
    < book/src/examples/selfhost-word-nat-conversion.sigmal \
    > /dev/null 2> "$work/word-nat-wrong.err"; then
    printf '%s\n' 'incorrect word-to-Nat conversion was accepted' >&2
    exit 1
fi
if ! grep -Fq 'expression does not have the expected type' \
    "$work/word-nat-wrong.err"; then
    cat "$work/word-nat-wrong.err" >&2
    printf '%s\n' 'incorrect word-to-Nat conversion failed for another reason' >&2
    exit 1
fi
# DECISION(2027-01-01): Check closeBodies with typed dependency stubs. Why: this isolates the function for proof-byte comparison when full-unit export reaches the depth guard. Rejected: copying closeBodies into a fixture (it could drift).
for boundary in Step closeBodies badMatchToken; do
    if ! grep -q "^$boundary = " book/src/examples/program-item-parse.sigmal; then
        printf '%s\n' "parser body boundary $boundary is missing" >&2
        exit 1
    fi
done
sed -e '/^Step =/,$d' -e '/^::/d' \
    -e 's/= \.std\.core;/= .seed.core;/' \
    -e 's/= \.machine;/= .seed.machine;/' \
    book/src/examples/program-item-parse.sigmal \
    > "$work/parser-bodies.sigmal"
cat book/src/examples/selfhost-parser-close-bodies-stubs.sigmal \
    >> "$work/parser-bodies.sigmal"
sed -n '/^closeBodies = /,/^badMatchToken = /{
    /^badMatchToken = /d
    /^::/d
    p
}' book/src/examples/program-item-parse.sigmal \
    >> "$work/parser-bodies.sigmal"
printf '%s\n' 'closeBodies' >> "$work/parser-bodies.sigmal"
"$work/source-caller" < "$work/parser-bodies.sigmal" \
    > "$work/parser-bodies.cbor"
printf '%s' '.p' | "$cli" prove --portable \
    "p=$work/parser-bodies.cbor" > "$work/parser-bodies-replayed.cbor"
"$cli" prove --unit seed=book/src/examples/selfhost-bool-root.sigmal \
    < "$work/parser-bodies.sigmal" > "$work/parser-bodies-rust.cbor"
cmp "$work/parser-bodies-replayed.cbor" "$work/parser-bodies-rust.cbor"
# FAILED(2027-01-02): checking the contiguous parser through badMatchToken with 1 GiB -> native scratch exhausted. Now: check closeBinders from its actual declaration with its required types.
for boundary in BinderType closeBinders finishMatchBody; do
    if ! grep -q "^$boundary = " book/src/examples/program-item-parse.sigmal; then
        printf '%s\n' "parser binder boundary $boundary is missing" >&2
        exit 1
    fi
done
sed -e '/^BinderType =/,$d' \
    -e 's/= \.std\.core;/= .seed.core;/' \
    -e 's/= \.machine;/= .seed.machine;/' \
    book/src/examples/program-item-parse.sigmal \
    > "$work/parser-binders.sigmal"
sed -n '/^closeBinders = /,/^finishMatchBody = /{
    /^finishMatchBody = /d
    p
}' book/src/examples/program-item-parse.sigmal \
    >> "$work/parser-binders.sigmal"
printf '%s\n' '&{ closeBinders = closeBinders; }' \
    >> "$work/parser-binders.sigmal"
"$work/source-caller" < "$work/parser-binders.sigmal" \
    > "$work/parser-binders.cbor"
printf '%s' '.p' | "$cli" prove --portable \
    "p=$work/parser-binders.cbor" > "$work/parser-binders-replayed.cbor"
"$cli" prove --unit seed=book/src/examples/selfhost-bool-root.sigmal \
    < "$work/parser-binders.sigmal" > "$work/parser-binders-rust.cbor"
cmp "$work/parser-binders-replayed.cbor" "$work/parser-binders-rust.cbor"
sed 's/kind = 7; first = binder.first;/kind = Bool.True; first = binder.first;/' \
    "$work/parser-binders.sigmal" > "$work/parser-binders-wrong.sigmal"
if cmp -s "$work/parser-binders.sigmal" "$work/parser-binders-wrong.sigmal"; then
    printf '%s\n' 'parser binder mutation missed its target' >&2
    exit 1
fi
if "$work/source-caller" < "$work/parser-binders-wrong.sigmal" \
    > /dev/null 2> "$work/parser-binders-wrong.err"; then
    printf '%s\n' 'wrong parser binder row was accepted' >&2
    exit 1
fi
if ! grep -Fq 'source check: status 4, code 7' \
    "$work/parser-binders-wrong.err"; then
    cat "$work/parser-binders-wrong.err" >&2
    printf '%s\n' 'wrong parser binder row failed for another reason' >&2
    exit 1
fi
for boundary in BinderType closeLocalBinders blockState; do
    if ! grep -q "^$boundary = " book/src/examples/program-item-parse.sigmal; then
        printf '%s\n' "parser local binder boundary $boundary is missing" >&2
        exit 1
    fi
done
sed -e '/^BinderType =/,$d' \
    -e 's/= \.std\.core;/= .seed.core;/' \
    -e 's/= \.machine;/= .seed.machine;/' \
    book/src/examples/program-item-parse.sigmal \
    > "$work/parser-local-binders.sigmal"
sed -n '/^closeLocalBinders = /,/^blockState = /{
    /^blockState = /d
    p
}' book/src/examples/program-item-parse.sigmal \
    >> "$work/parser-local-binders.sigmal"
printf '%s\n' '&{ closeLocalBinders = closeLocalBinders; }' \
    >> "$work/parser-local-binders.sigmal"
"$work/source-caller" < "$work/parser-local-binders.sigmal" \
    > "$work/parser-local-binders.cbor"
printf '%s' '.p' | "$cli" prove --portable \
    "p=$work/parser-local-binders.cbor" \
    > "$work/parser-local-binders-replayed.cbor"
"$cli" prove --unit seed=book/src/examples/selfhost-bool-root.sigmal \
    < "$work/parser-local-binders.sigmal" \
    > "$work/parser-local-binders-rust.cbor"
cmp "$work/parser-local-binders-replayed.cbor" \
    "$work/parser-local-binders-rust.cbor"
sed 's/kind = 21; first = binder.first;/kind = Bool.True; first = binder.first;/' \
    "$work/parser-local-binders.sigmal" \
    > "$work/parser-local-binders-wrong.sigmal"
if cmp -s "$work/parser-local-binders.sigmal" \
    "$work/parser-local-binders-wrong.sigmal"; then
    printf '%s\n' 'parser local binder mutation missed its target' >&2
    exit 1
fi
if "$work/source-caller" < "$work/parser-local-binders-wrong.sigmal" \
    > /dev/null 2> "$work/parser-local-binders-wrong.err"; then
    printf '%s\n' 'wrong parser local binder row was accepted' >&2
    exit 1
fi
if ! grep -Fq 'source check: status 4, code 7' \
    "$work/parser-local-binders-wrong.err"; then
    cat "$work/parser-local-binders-wrong.err" >&2
    printf '%s\n' 'wrong parser local binder row failed for another reason' >&2
    exit 1
fi
for boundary in octet error leaf projectionTree projectLeaf scannerFault \
    prepareProjection advance; do
    if ! grep -q "^$boundary = " book/src/examples/program-item-parse.sigmal; then
        printf '%s\n' "parser projection boundary $boundary is missing" >&2
        exit 1
    fi
done
sed -n '1,/^octet = /{
    /^octet = /d
    p
}' book/src/examples/program-item-parse.sigmal | \
    sed -e 's/= \.std\.core;/= .seed.core;/' \
        -e 's/= \.machine;/= .seed.machine;/' \
    > "$work/parser-prefix.sigmal"
cat "$work/parser-prefix.sigmal" > "$work/parser-projections.sigmal"
sed -n '/^projectionTree = /,/^projectLeaf = /{
    /^projectLeaf = /d
    p
}' book/src/examples/program-item-parse.sigmal \
    >> "$work/parser-projections.sigmal"
sed -n '/^scannerFault = /,/^prepareProjection = /{
    /^prepareProjection = /d
    p
}' book/src/examples/program-item-parse.sigmal \
    >> "$work/parser-projections.sigmal"
printf '%s\n' '&{ projectionTree = projectionTree; projectionKeys = projectionKeys; }' \
    >> "$work/parser-projections.sigmal"
"$work/source-caller" < "$work/parser-projections.sigmal" \
    > "$work/parser-projections.cbor"
printf '%s' '.p' | "$cli" prove --portable \
    "p=$work/parser-projections.cbor" \
    > "$work/parser-projections-replayed.cbor"
"$cli" prove --unit seed=book/src/examples/selfhost-bool-root.sigmal \
    < "$work/parser-projections.sigmal" \
    > "$work/parser-projections-rust.cbor"
cmp "$work/parser-projections-replayed.cbor" \
    "$work/parser-projections-rust.cbor"
sed 's/projectionTree rest end (wrapAdd8 depth 1)/projectionTree rest depth (wrapAdd8 depth 1)/' \
    "$work/parser-projections.sigmal" \
    > "$work/parser-projections-wrong.sigmal"
if cmp -s "$work/parser-projections.sigmal" \
    "$work/parser-projections-wrong.sigmal"; then
    printf '%s\n' 'parser projection mutation missed its target' >&2
    exit 1
fi
if "$work/source-caller" < "$work/parser-projections-wrong.sigmal" \
    > /dev/null 2> "$work/parser-projections-wrong.err"; then
    printf '%s\n' 'wrong parser projection argument was accepted' >&2
    exit 1
fi
if ! grep -Fq 'source check: status 4, code 7' \
    "$work/parser-projections-wrong.err"; then
    cat "$work/parser-projections-wrong.err" >&2
    printf '%s\n' 'wrong parser projection argument failed for another reason' >&2
    exit 1
fi
cat "$work/parser-prefix.sigmal" > "$work/parser-advance.sigmal"
sed -n '/^error = /,/^leaf = /{
    /^leaf = /d
    p
}' book/src/examples/program-item-parse.sigmal \
    >> "$work/parser-advance.sigmal"
cat book/src/examples/selfhost-parser-advance-stubs.sigmal \
    >> "$work/parser-advance.sigmal"
sed -n '/^advance = /,/^\\ (input : Bytes)/{
    /^\\ (input : Bytes)/d
    p
}' book/src/examples/program-item-parse.sigmal \
    >> "$work/parser-advance.sigmal"
printf '%s\n' '&{ advance = advance; }' >> "$work/parser-advance.sigmal"
"$work/source-caller" < "$work/parser-advance.sigmal" \
    > "$work/parser-advance.cbor"
printf '%s' '.p' | "$cli" prove --portable \
    "p=$work/parser-advance.cbor" > "$work/parser-advance-replayed.cbor"
"$cli" prove --unit seed=book/src/examples/selfhost-bool-root.sigmal \
    < "$work/parser-advance.sigmal" > "$work/parser-advance-rust.cbor"
cmp "$work/parser-advance-replayed.cbor" "$work/parser-advance-rust.cbor"
sed 's/True => startMatch ready.state/True => startMatch s/' \
    "$work/parser-advance.sigmal" > "$work/parser-advance-other-state.sigmal"
if cmp -s "$work/parser-advance.sigmal" \
    "$work/parser-advance-other-state.sigmal"; then
    printf '%s\n' 'parser state argument mutation missed its target' >&2
    exit 1
fi
"$cli" prove --unit seed=book/src/examples/selfhost-bool-root.sigmal \
    < "$work/parser-advance-other-state.sigmal" \
    > "$work/parser-advance-other-state.cbor"
if cmp -s "$work/parser-advance-other-state.cbor" \
    "$work/parser-advance-rust.cbor"; then
    printf '%s\n' 'parser advance stub hid a changed state argument' >&2
    exit 1
fi
sed 's/Continue next => advance k ready.current.rest next;/Continue next => advance fuel ready.current.rest next;/' \
    "$work/parser-advance.sigmal" > "$work/parser-advance-wrong.sigmal"
if cmp -s "$work/parser-advance.sigmal" "$work/parser-advance-wrong.sigmal"; then
    printf '%s\n' 'parser advance mutation missed its target' >&2
    exit 1
fi
if "$work/source-caller" < "$work/parser-advance-wrong.sigmal" \
    > /dev/null 2> "$work/parser-advance-wrong.err"; then
    printf '%s\n' 'nondecreasing parser call was accepted' >&2
    exit 1
fi
if ! grep -Fq 'source check: status 4, code 8' \
    "$work/parser-advance-wrong.err"; then
    cat "$work/parser-advance-wrong.err" >&2
    printf '%s\n' 'nondecreasing parser call failed for another reason' >&2
    exit 1
fi
for boundary in leaf leafKind isBinder withPhase ascriptionContext \
    bareBlockHead ascriptionError startAscription; do
    if ! grep -q "^$boundary = " book/src/examples/program-item-parse.sigmal; then
        printf '%s\n' "parser ascription boundary $boundary is missing" >&2
        exit 1
    fi
done
cat "$work/parser-prefix.sigmal" > "$work/parser-ascription.sigmal"
sed -n '/^leaf = /,/^leafKind = /{
    /^leafKind = /d
    p
}' book/src/examples/program-item-parse.sigmal \
    >> "$work/parser-ascription.sigmal"
sed -n '/^isBinder = /,/^withPhase = /{
    /^withPhase = /d
    p
}' book/src/examples/program-item-parse.sigmal \
    >> "$work/parser-ascription.sigmal"
sed -n '/^ascriptionContext = /,/^startAscription = /{
    /^startAscription = /d
    p
}' book/src/examples/program-item-parse.sigmal \
    >> "$work/parser-ascription.sigmal"
printf '%s\n' '&{ ascriptionContext = ascriptionContext; bareBlockHead = bareBlockHead; ascriptionError = ascriptionError; }' \
    >> "$work/parser-ascription.sigmal"
"$work/source-caller" < "$work/parser-ascription.sigmal" \
    > "$work/parser-ascription.cbor"
printf '%s' '.p' | "$cli" prove --portable \
    "p=$work/parser-ascription.cbor" \
    > "$work/parser-ascription-replayed.cbor"
"$cli" prove --unit seed=book/src/examples/selfhost-bool-root.sigmal \
    < "$work/parser-ascription.sigmal" \
    > "$work/parser-ascription-rust.cbor"
cmp "$work/parser-ascription-replayed.cbor" \
    "$work/parser-ascription-rust.cbor"
for boundary in merge group Prepared advance; do
    if ! grep -q "^$boundary = " book/src/examples/program-item-parse.sigmal; then
        printf '%s\n' "parser preparation boundary $boundary is missing" >&2
        exit 1
    fi
done
cat "$work/parser-prefix.sigmal" > "$work/parser-project-leaf.sigmal"
sed -n '/^merge = /,/^group = /{
    /^group = /d
    p
}' book/src/examples/program-item-parse.sigmal \
    >> "$work/parser-project-leaf.sigmal"
sed -n '/^projectionTree = /,/^ascriptionContext = /{
    /^ascriptionContext = /d
    /^::/d
    p
}' book/src/examples/program-item-parse.sigmal \
    >> "$work/parser-project-leaf.sigmal"
printf '%s\n' '&{ merge = merge; projectionTree = projectionTree; projectLeaf = projectLeaf; }' \
    >> "$work/parser-project-leaf.sigmal"
"$work/source-caller" < "$work/parser-project-leaf.sigmal" \
    > "$work/parser-project-leaf.cbor"
printf '%s' '.p' | "$cli" prove --portable \
    "p=$work/parser-project-leaf.cbor" \
    > "$work/parser-project-leaf-replayed.cbor"
"$cli" prove --unit seed=book/src/examples/selfhost-bool-root.sigmal \
    < "$work/parser-project-leaf.sigmal" \
    > "$work/parser-project-leaf-rust.cbor"
cmp "$work/parser-project-leaf-replayed.cbor" \
    "$work/parser-project-leaf-rust.cbor"
cat "$work/parser-prefix.sigmal" > "$work/parser-prepare.sigmal"
sed -n '/^Prepared = /,/^advance = /{
    /^advance = /d
    p
}' book/src/examples/program-item-parse.sigmal \
    >> "$work/parser-prepare.sigmal"
printf '%s\n' 'prepare' >> "$work/parser-prepare.sigmal"
"$work/source-caller" < "$work/parser-prepare.sigmal" \
    > "$work/parser-prepare.cbor"
# DECISION(2027-01-02): Compare open prepare values through a checked identity proof. Why: direct Rust proof export unfolds projectionKeys 63 beyond its depth limit. Rejected: comparing constant results (it drops unused definitions).
sed '$d' "$work/parser-prepare.sigmal" \
    > "$work/parser-prepare-conversion.sigmal"
cat book/src/examples/selfhost-parser-prepare-conversion.sigmal \
    >> "$work/parser-prepare-conversion.sigmal"
proof_line=$(($(wc -l < "$work/parser-prepare-conversion.sigmal") - 1))
"$cli" check --check-steps 500000000 --check-nodes 10000000 \
    --unit seed=book/src/examples/selfhost-bool-root.sigmal \
    --portable "p=$work/parser-prepare.cbor" \
    < "$work/parser-prepare-conversion.sigmal"
sed 's/projectionKeys 63 t/projectionKeys 62 t/' \
    "$work/parser-prepare-conversion.sigmal" \
    > "$work/parser-prepare-wrong-fuel.sigmal"
sed 's/rows = path.rows;/rows = s.rows;/' \
    "$work/parser-prepare-conversion.sigmal" \
    > "$work/parser-prepare-wrong-rows.sigmal"
for mutation in fuel rows; do
    if cmp -s "$work/parser-prepare-conversion.sigmal" \
        "$work/parser-prepare-wrong-$mutation.sigmal"; then
        printf '%s\n' "parser preparation $mutation mutation missed its target" >&2
        exit 1
    fi
    if "$cli" check --check-steps 500000000 --check-nodes 10000000 \
        --unit seed=book/src/examples/selfhost-bool-root.sigmal \
        --portable "p=$work/parser-prepare.cbor" \
        < "$work/parser-prepare-wrong-$mutation.sigmal" \
        > /dev/null 2> "$work/parser-prepare-wrong-$mutation.err"; then
        printf '%s\n' "wrong parser preparation $mutation was accepted" >&2
        exit 1
    fi
    if ! grep -Fq "<stdin>:$proof_line:" \
        "$work/parser-prepare-wrong-$mutation.err" || \
        ! grep -Fq 'expression does not have the expected type' \
            "$work/parser-prepare-wrong-$mutation.err"; then
        cat "$work/parser-prepare-wrong-$mutation.err" >&2
        printf '%s\n' "wrong parser preparation $mutation failed for another reason" >&2
        exit 1
    fi
done
"$work/source-caller" \
    < book/src/examples/selfhost-closed-record-enum-root-source.sigmal \
    > "$work/closed-record.cbor"
"$cli" replay book/src/examples/selfhost-closed-record-enum-claim.sigmal \
    --unit seed=book/src/examples/selfhost-bool-root.sigmal \
    --check-steps 500000000 --check-nodes 10000000 \
    < "$work/closed-record.cbor"
"$work/source-caller" \
    < book/src/examples/selfhost-closed-record-enum-first-arm.sigmal \
    > "$work/closed-record-first-arm.cbor"
"$cli" replay book/src/examples/selfhost-closed-record-enum-claim.sigmal \
    --unit seed=book/src/examples/selfhost-bool-root.sigmal \
    --check-steps 500000000 --check-nodes 10000000 \
    < "$work/closed-record-first-arm.cbor"
printf '%s' '.p' | "$cli" x86_64-ir closedEnum 'U64,U64->U64' \
    --check-steps 500000000 --check-nodes 10000000 \
    --portable "p=$work/closed-record.cbor" > "$work/closed-record.ll"
"$llc" -O0 -relocation-model=pic -filetype=obj \
    -o "$work/closed-record.o" "$work/closed-record.ll"
"$cc" -O2 -std=c11 -Wall -Wextra -Werror \
    compiler/tests/program-closed-record-enum-caller.c \
    "$work/closed-record.o" -o "$work/closed-record-caller"
"$work/closed-record-caller"
"$work/source-caller" \
    < book/src/examples/selfhost-nested-record-enum-root-source.sigmal \
    > "$work/nested-record.cbor"
"$cli" replay book/src/examples/selfhost-closed-record-enum-claim.sigmal \
    --unit seed=book/src/examples/selfhost-bool-root.sigmal \
    --check-steps 500000000 --check-nodes 10000000 \
    < "$work/nested-record.cbor"
printf '%s' '.p' | "$cli" x86_64-ir closedEnum 'U64,U64->U64' \
    --check-steps 500000000 --check-nodes 10000000 \
    --portable "p=$work/nested-record.cbor" > "$work/nested-record.ll"
"$llc" -O0 -relocation-model=pic -filetype=obj \
    -o "$work/nested-record.o" "$work/nested-record.ll"
"$cc" -O2 -std=c11 -Wall -Wextra -Werror \
    compiler/tests/program-closed-record-enum-caller.c \
    "$work/nested-record.o" -o "$work/nested-record-caller"
"$work/nested-record-caller"
sed 's/end = end;/end = Stage.Open;/' \
    book/src/examples/selfhost-closed-record-enum-root-source.sigmal \
    > "$work/bad-closed-record.sigmal"
if "$work/source-caller" < "$work/bad-closed-record.sigmal" \
    > /dev/null 2> "$work/bad-closed-record.err"; then
    printf '%s\n' 'wrong closed record payload was accepted' >&2
    exit 1
fi
sed 's/\.std\.core/\.seed.core/g; s/\.machine/\.seed.machine/g' \
    book/src/examples/program-token-seed.sigmal > "$work/source.sigmal"
"$work/source-caller" < "$work/source.sigmal" > "$work/seed.cbor"
printf '%s' '.p' | "$cli" check --portable "p=$work/seed.cbor" \
    --check-steps 10000000 --check-nodes 1000000
"$cli" replay book/src/examples/selfhost-token-seed-claim.sigmal \
    --unit seed=book/src/examples/selfhost-bool-root.sigmal \
    --check-steps 500000000 --check-nodes 10000000 \
    < "$work/seed.cbor"
sed 's/step : State -> Bytes -> Frame/step : State -> Bytes -> State/' \
    book/src/examples/selfhost-token-seed-claim.sigmal \
    > "$work/wrong-claim.sigmal"
if cmp -s book/src/examples/selfhost-token-seed-claim.sigmal \
    "$work/wrong-claim.sigmal"; then
    printf '%s\n' 'wrong token seed claim did not change' >&2
    exit 1
fi
"$cli" check --unit seed=book/src/examples/selfhost-bool-root.sigmal \
    < "$work/wrong-claim.sigmal"
if "$cli" replay "$work/wrong-claim.sigmal" \
    --unit seed=book/src/examples/selfhost-bool-root.sigmal \
    --check-steps 500000000 --check-nodes 10000000 \
    < "$work/seed.cbor" > /dev/null 2> "$work/wrong.err"; then
    printf '%s\n' 'wrong token seed claim replayed' >&2
    exit 1
fi
if ! grep -Fq 'proof claim differs from the requested type' "$work/wrong.err"; then
    cat "$work/wrong.err" >&2
    printf '%s\n' 'wrong token seed claim failed for another reason' >&2
    exit 1
fi
printf '%s' '.p' | "$cli" x86_64-ir tokenSeed retained \
    --check-steps 500000000 --check-nodes 10000000 \
    --portable "p=$work/seed.cbor" > "$work/token.ll"
"$llc" -O0 -relocation-model=pic -filetype=obj \
    -o "$work/token.o" "$work/token.ll"
"$cc" -O2 -std=c11 -Wall -Wextra -Werror \
    compiler/tests/program-token-seed-caller.c "$work/token.o" \
    -o "$work/token-caller"
"$work/token-caller"
"$cli" x86_64-ir tokenReplay program \
    --check-steps 500000000 --check-nodes 10000000 \
    --portable "tokenSeed=$work/seed.cbor" \
    < book/src/examples/program-token-replay.sigmal > "$work/replay.ll"
"$llc" -O0 -relocation-model=pic -filetype=obj \
    -o "$work/replay.o" "$work/replay.ll"
# shortcut: use 64 KiB for this proof-backed stress run; restore 1 MiB when it runs faster.
"$cc" -O2 -std=c11 -Wall -Wextra -Werror \
    -DTOKEN_REPLAY_SOURCE_BYTES=65536 -DTOKEN_REPLAY_SCRATCH_WORDS=262144 \
    compiler/tests/program-token-replay-caller.c "$work/replay.o" \
    -o "$work/replay-caller"
"$work/replay-caller" book/src/examples/program-token-seed.sigmal \
    book/src/examples/program-token-replay.sigmal
"$cli" x86_64-ir rustTokenReplay program \
    --check-steps 10000000 --check-nodes 1000000 \
    --unit tokenSeed=book/src/examples/program-token-seed.sigmal \
    < book/src/examples/program-token-replay.sigmal > "$work/source-replay.ll"
"$llc" -O0 -relocation-model=pic -filetype=obj \
    -o "$work/source-replay.o" "$work/source-replay.ll"
"$cc" -O2 -std=c11 -Wall -Wextra -Werror \
    compiler/tests/program-token-replay-compare.c \
    "$work/replay.o" "$work/source-replay.o" -o "$work/replay-compare"
"$work/replay-compare"
sed 's/event 132 /event 133 /' \
    book/src/examples/program-token-seed.sigmal > "$work/mutant.sigmal"
if cmp -s book/src/examples/program-token-seed.sigmal "$work/mutant.sigmal"; then
    printf '%s\n' 'mutant token seed did not change' >&2
    exit 1
fi
"$cli" x86_64-ir rustTokenReplay program \
    --check-steps 10000000 --check-nodes 1000000 \
    --unit "tokenSeed=$work/mutant.sigmal" \
    < book/src/examples/program-token-replay.sigmal > "$work/mutant.ll"
"$llc" -O0 -relocation-model=pic -filetype=obj \
    -o "$work/mutant.o" "$work/mutant.ll"
"$cc" -O2 -std=c11 -Wall -Wextra -Werror \
    compiler/tests/program-token-replay-compare.c \
    "$work/replay.o" "$work/mutant.o" -o "$work/mutant-compare"
if "$work/mutant-compare" > /dev/null 2> "$work/mutant.err"; then
    printf '%s\n' 'mutant token seed matched the proof-backed scanner' >&2
    exit 1
fi
if ! grep -Fq 'token record mismatch' "$work/mutant.err"; then
    cat "$work/mutant.err" >&2
    printf '%s\n' 'mutant comparison failed for another reason' >&2
    exit 1
fi
"$cli" x86_64-ir retainedItem retained \
    --check-steps 500000000 --check-nodes 10000000 \
    --unit sourceRootValue=book/src/examples/program-source-check-root-value.sigmal \
    --unit unitResolveCore=book/src/examples/program-unit-resolve-core.sigmal \
    --unit tokenSeed=book/src/examples/program-token-seed.sigmal \
    --unit itemParse=book/src/examples/program-item-parse.sigmal \
    --unit sourceCheckDependentCore=book/src/examples/program-source-check-dependent-core.sigmal \
    --unit sourceCheckCore=book/src/examples/program-source-check-core.sigmal \
    --unit dependentKernel=book/src/examples/program-dependent-kernel.sigmal \
    < book/src/examples/program-dependent-retained-step.sigmal \
    > "$work/retained.ll"
"$llc" -O0 -relocation-model=pic -filetype=obj \
    -o "$work/retained.o" "$work/retained.ll"
"$cc" -O2 -std=c11 -Wall -Wextra -Werror \
    compiler/tests/program-dependent-retained-step-caller.c \
    "$work/retained.o" "$work/root.o" -o "$work/retained-caller"
"$work/retained-caller" || {
    printf '%s\n' 'retained item regression failed' >&2
    exit 1
}
"$cli" x86_64-ir scanOutline program \
    --check-steps 500000000 --check-nodes 10000000 \
    --unit tokenSeed=book/src/examples/program-token-seed.sigmal \
    --unit tokenReplay=book/src/examples/program-token-replay.sigmal \
    --unit itemOutline=book/src/examples/program-item-outline.sigmal \
    < book/src/examples/program-token-outline.sigmal > "$work/outline.ll"
"$llc" -O0 -relocation-model=pic -filetype=obj \
    -o "$work/outline.o" "$work/outline.ll"
"$cc" -O2 -std=c11 -Wall -Wextra -Werror \
    compiler/tests/program-token-seed-retained-caller.c \
    "$work/outline.o" "$work/retained.o" \
    -o "$work/retained-seed-caller"
"$work/retained-seed-caller" "$work/seed.cbor" \
    < "$work/source.sigmal" || {
    printf '%s\n' 'retained full-seed proof check failed' >&2
    exit 1
}
# DECISION(2027-01-02): Check replay through the retained unit link. Why: a runnable second unit exercises checked imports without merging source scopes. Rejected: concatenating the units (it cannot test the import handoff).
sed 's/\.std\.core/\.seed.core/g; s/\.machine/\.seed.machine/g' \
    book/src/examples/program-token-replay.sigmal \
    > "$work/replay-source.sigmal"
"$cc" -O2 -std=c11 -Wall -Wextra -Werror -DSIGMAL_LINKED_PAIR \
    compiler/tests/program-token-seed-retained-caller.c \
    "$work/outline.o" "$work/retained.o" \
    -o "$work/linked-caller"
if ! grep -Fq 'seed = .tokenSeed;' "$work/replay-source.sigmal"; then
    printf '%s\n' 'replay import boundary is missing' >&2
    exit 1
fi
awk '$0 == "seed = .tokenSeed;" { print "converter = .wordNat;" } { print }' \
    "$work/replay-source.sigmal" > "$work/replay-linked.sigmal"
"$work/linked-caller" "$work/word-nat.cbor" "$work/source.sigmal" \
    "$work/replay-linked.sigmal" \
    < book/src/examples/selfhost-word-nat-root-source.sigmal \
    > "$work/linked.cbor"
printf '%s' '.p' | "$cli" check --portable "p=$work/linked.cbor" \
    --check-steps 500000000 --check-nodes 10000000
printf '%s' '.p' | "$cli" x86_64-ir tokenReplay program \
    --check-steps 500000000 --check-nodes 10000000 \
    --portable "p=$work/linked.cbor" > "$work/linked.ll"
"$llc" -O0 -relocation-model=pic -filetype=obj \
    -o "$work/linked.o" "$work/linked.ll"
"$cc" -O2 -std=c11 -Wall -Wextra -Werror \
    -DTOKEN_REPLAY_SOURCE_BYTES=65536 -DTOKEN_REPLAY_SCRATCH_WORDS=262144 \
    compiler/tests/program-token-replay-caller.c "$work/linked.o" \
    -o "$work/linked-replay-caller"
"$work/linked-replay-caller" book/src/examples/program-token-seed.sigmal \
    book/src/examples/program-token-replay.sigmal
"$cc" -O2 -std=c11 -Wall -Wextra -Werror \
    compiler/tests/program-token-replay-compare.c \
    "$work/linked.o" "$work/source-replay.o" -o "$work/linked-compare"
"$work/linked-compare"
if ! grep -q '^nextRecord = ' book/src/examples/program-item-parse.sigmal ||
   ! grep -q '^enumPhaseStep = ' book/src/examples/program-item-parse.sigmal; then
    printf '%s\n' 'parser prefix boundary is missing' >&2
    exit 1
fi
sed -e '/^nextRecord =/,$d' \
    -e 's/\.std\.core/.seed.core/g' \
    -e 's/\.machine/.seed.machine/g' \
    book/src/examples/program-item-parse.sigmal \
    > "$work/retained-parser.sigmal"
# DECISION(2027-01-02): Export otherwise unused parser definitions. Why: re-exporting only enumPhaseStep could hide a well-typed miselaboration.
cat >> "$work/retained-parser.sigmal" <<'SIGMAL'
&{ empty = empty; read64 = read64; token = token; octet = octet; u64 = u64;
    record = record; encode = encode; error = error;
    leafKind = leafKind; group = group; withPhase = withPhase;
    matchStep = matchStep; nextMatch = nextMatch; hasCloser = hasCloser;
    closeOuter = closeOuter; closeAscription = closeAscription;
    closeBodies = closeBodies; badMatchToken = badMatchToken;
    finishMatchBody = finishMatchBody; enumPhaseStep = enumPhaseStep; }
SIGMAL
"$cli" prove --unit seed=book/src/examples/selfhost-bool-root.sigmal \
    --check-steps 500000000 --check-nodes 10000000 \
    < "$work/retained-parser.sigmal" > "$work/retained-parser-rust.cbor"
"$cc" -O2 -std=c11 -Wall -Wextra -Werror \
    -DSIGMAL_PARSER_PREFIX \
    compiler/tests/program-token-seed-retained-caller.c \
    "$work/outline.o" "$work/retained.o" \
    -o "$work/retained-parser-caller"
"$work/retained-parser-caller" \
    < "$work/retained-parser.sigmal" \
    > "$work/retained-parser-raw.cbor" || {
    printf '%s\n' 'retained parser prefix proof check failed' >&2
    exit 1
}
printf '%s' '.p' | "$cli" prove --portable \
    "p=$work/retained-parser-raw.cbor" \
    --check-steps 500000000 --check-nodes 10000000 \
    > "$work/retained-parser-reexport.cbor"
cmp "$work/retained-parser-reexport.cbor" "$work/retained-parser-rust.cbor"
if ! grep -q '^advance = ' book/src/examples/program-item-parse.sigmal ||
   ! grep -q '^\\ (input : Bytes)' book/src/examples/program-item-parse.sigmal; then
    printf '%s\n' 'full parser boundary is missing' >&2
    exit 1
fi
sed -e '/^\\ (input : Bytes)/,$d' \
    -e 's/\.std\.core/.seed.core/g' \
    -e 's/\.machine/.seed.machine/g' \
    book/src/examples/program-item-parse.sigmal \
    > "$work/retained-parser-full.sigmal"
printf '\nadvance\n' >> "$work/retained-parser-full.sigmal"
"$work/retained-parser-caller" \
    < "$work/retained-parser-full.sigmal" \
    > "$work/retained-parser-full-raw.cbor" \
    2> "$work/retained-parser-full.err" || {
    cat "$work/retained-parser-full.err" >&2
    printf '%s\n' 'retained full parser check failed' >&2
    exit 1
}
if ! grep -Fq 'retained checked 95 items' "$work/retained-parser-full.err"; then
    cat "$work/retained-parser-full.err" >&2
    printf '%s\n' 'retained full parser item count changed' >&2
    exit 1
fi
sed '$d' "$work/retained-parser-full.sigmal" \
    > "$work/retained-parser-conversion.sigmal"
cat book/src/examples/selfhost-parser-advance-conversion.sigmal \
    >> "$work/retained-parser-conversion.sigmal"
proof_line=$(($(wc -l < "$work/retained-parser-conversion.sigmal") - 1))
"$cli" check --unit seed=book/src/examples/selfhost-bool-root.sigmal \
    --portable "p=$work/retained-parser-full-raw.cbor" \
    --check-steps 500000000 --check-nodes 10000000 \
    < "$work/retained-parser-conversion.sigmal"
sed 's/startMatch ready.state/startMatch s/' \
    "$work/retained-parser-conversion.sigmal" \
    > "$work/retained-parser-wrong-state.sigmal"
sed 's/depth = base.depth;/depth = closed.depth;/' \
    "$work/retained-parser-conversion.sigmal" \
    > "$work/retained-parser-wrong-group.sigmal"
for mutation in state group; do
    if cmp -s "$work/retained-parser-conversion.sigmal" \
        "$work/retained-parser-wrong-$mutation.sigmal"; then
        printf '%s\n' "parser $mutation mutation missed its target" >&2
        exit 1
    fi
    if "$cli" check --unit seed=book/src/examples/selfhost-bool-root.sigmal \
        --portable "p=$work/retained-parser-full-raw.cbor" \
        --check-steps 500000000 --check-nodes 10000000 \
        < "$work/retained-parser-wrong-$mutation.sigmal" \
        > /dev/null 2> "$work/retained-parser-wrong-$mutation.err"; then
        printf '%s\n' "wrong parser $mutation was accepted" >&2
        exit 1
    fi
    if ! grep -Fq "<stdin>:$proof_line:" \
        "$work/retained-parser-wrong-$mutation.err" || \
        ! grep -Fq 'expression does not have the expected type' \
            "$work/retained-parser-wrong-$mutation.err"; then
        cat "$work/retained-parser-wrong-$mutation.err" >&2
        printf '%s\n' "wrong parser $mutation failed for another reason" >&2
        exit 1
    fi
done
# DECISION(2027-01-02): Check the parser entry with the ordinary converter. Why: the seed parser rejects rooted calls in expression position, and its root has no converter. Rejected: a compiler-only conversion primitive (it would bypass self-hosting).
if ! grep -q '^pred = ' book/src/examples/selfhost-word-nat-root-source.sigmal ||
   ! grep -q '^wordNat$' book/src/examples/selfhost-word-nat-root-source.sigmal; then
    printf '%s\n' 'word-to-Nat source boundary is missing' >&2
    exit 1
fi
sed '$d' "$work/retained-parser-full.sigmal" > "$work/retained-parser-entry.sigmal"
sed -n '/^pred = /,$p' book/src/examples/selfhost-word-nat-root-source.sigmal |
    sed '$d' >> "$work/retained-parser-entry.sigmal"
sed -n '/^\\ (input : Bytes)/,$p' book/src/examples/program-item-parse.sigmal |
    sed 's/\.std\.low\.convert\.u32\.nat allowance/wordNat allowance/' \
    >> "$work/retained-parser-entry.sigmal"
if ! grep -Fq 'advance (wordNat allowance)' "$work/retained-parser-entry.sigmal"; then
    printf '%s\n' 'parser entry conversion was not replaced' >&2
    exit 1
fi
"$work/retained-parser-caller" \
    < "$work/retained-parser-entry.sigmal" \
    > "$work/retained-parser-entry-raw.cbor" \
    2> "$work/retained-parser-entry.err" || {
    cat "$work/retained-parser-entry.err" >&2
    printf '%s\n' 'retained parser entry check failed' >&2
    exit 1
}
if ! grep -Fq 'retained checked 103 items' "$work/retained-parser-entry.err"; then
    cat "$work/retained-parser-entry.err" >&2
    printf '%s\n' 'retained parser entry item count changed' >&2
    exit 1
fi
printf '%s' '.p' | "$cli" check --portable \
    "p=$work/retained-parser-entry-raw.cbor" \
    --check-steps 500000000 --check-nodes 10000000
sed '/^\\ (input : Bytes)/,$d' book/src/examples/program-item-parse.sigmal \
    > "$work/retained-parser-entry-conversion.sigmal"
cat >> "$work/retained-parser-entry-conversion.sigmal" <<'SIGMAL'
checked = .p;
Same = \ (A : $ { 0 }) (x : A) (y : A) -> $ { 0 } = #{
    Refl : Same A x x;
};
EntryType = Bytes -> U32 -> Result Bytes Bytes;
SIGMAL
sed -n '/^\\ (input : Bytes)/,$p' book/src/examples/program-item-parse.sigmal |
    sed -e '1s/^/standard = /' -e '$s/$/;/' \
    >> "$work/retained-parser-entry-conversion.sigmal"
cat >> "$work/retained-parser-entry-conversion.sigmal" <<'SIGMAL'
proof : Same EntryType checked standard = Same.Refl EntryType checked;
proof
SIGMAL
proof_line=$(($(wc -l < "$work/retained-parser-entry-conversion.sigmal") - 1))
"$cli" check --portable "p=$work/retained-parser-entry-raw.cbor" \
    --check-steps 500000000 --check-nodes 10000000 \
    < "$work/retained-parser-entry-conversion.sigmal"
sed 's/\.std\.low\.convert\.u32\.nat allowance/.std.low.convert.u32.nat 0/' \
    "$work/retained-parser-entry-conversion.sigmal" \
    > "$work/retained-parser-entry-wrong.sigmal"
if cmp -s "$work/retained-parser-entry-conversion.sigmal" \
    "$work/retained-parser-entry-wrong.sigmal"; then
    printf '%s\n' 'parser entry mutation missed its target' >&2
    exit 1
fi
if "$cli" check --portable "p=$work/retained-parser-entry-raw.cbor" \
    --check-steps 500000000 --check-nodes 10000000 \
    < "$work/retained-parser-entry-wrong.sigmal" \
    > /dev/null 2> "$work/retained-parser-entry-wrong.err"; then
    printf '%s\n' 'wrong parser entry was accepted' >&2
    exit 1
fi
if ! grep -Fq "<stdin>:$proof_line:" \
    "$work/retained-parser-entry-wrong.err" || \
    ! grep -Fq 'expression does not have the expected type' \
        "$work/retained-parser-entry-wrong.err"; then
    cat "$work/retained-parser-entry-wrong.err" >&2
    printf '%s\n' 'wrong parser entry failed for another reason' >&2
    exit 1
fi
printf '%s' '.p' | "$cli" x86_64-ir itemParse program/1 --portable \
    "p=$work/retained-parser-entry-raw.cbor" \
    --check-steps 500000000 --check-nodes 10000000 \
    > "$work/retained-parser-entry.ll"
"$llc" -O0 -relocation-model=pic -filetype=obj \
    -o "$work/retained-parser-entry.o" "$work/retained-parser-entry.ll"
"$cc" -O2 -std=c11 -Wall -Wextra -Werror \
    compiler/tests/program-item-parse-caller.c \
    "$work/retained-parser-entry.o" -o "$work/retained-parser-entry-caller"
"$work/retained-parser-entry-caller"
# DECISION(2027-01-02): Put an ordinary type alias in definition slot 255. Why: a field using that alias must not become the source self marker.
printf '%s\n' '&{ Nat; } = .seed.core;' > "$work/wide-definitions.sigmal"
i=0
while [ "$i" -lt 253 ]; do
    printf 'd%s = 0;\n' "$i" >> "$work/wide-definitions.sigmal"
    i=$((i + 1))
done
cat >> "$work/wide-definitions.sigmal" <<'SIGMAL'
D = Nat;
E = #{ A(x : D); B; };
value = E.A 7;
tail0 = value;
SIGMAL
i=1
while [ "$i" -lt 42 ]; do
    prior=$((i - 1))
    printf 'tail%s = tail%s;\n' "$i" "$prior" \
        >> "$work/wide-definitions.sigmal"
    i=$((i + 1))
done
printf '%s\n' 'tail41' >> "$work/wide-definitions.sigmal"
"$work/retained-parser-caller" \
    < "$work/wide-definitions.sigmal" \
    > "$work/wide-definitions-raw.cbor" \
    2> "$work/wide-definitions.err" || {
    cat "$work/wide-definitions.err" >&2
    printf '%s\n' 'wide retained definitions failed' >&2
    exit 1
}
if ! grep -Fq 'retained checked 300 items' "$work/wide-definitions.err"; then
    cat "$work/wide-definitions.err" >&2
    printf '%s\n' 'wide retained item count changed' >&2
    exit 1
fi
printf '%s' '.p' | "$cli" check --portable \
    "p=$work/wide-definitions-raw.cbor" \
    --check-steps 500000000 --check-nodes 10000000
sed '$d' "$work/wide-definitions.sigmal" \
    > "$work/wide-definitions-conversion.sigmal"
cat >> "$work/wide-definitions-conversion.sigmal" <<'SIGMAL'
checked = .p;
Same = \ (A : $ { 0 }) (x : A) (y : A) -> $ { 0 } = #{
    Refl : Same A x x;
};
proof : Same E checked value = Same.Refl E checked;
proof
SIGMAL
proof_line=$(($(wc -l < "$work/wide-definitions-conversion.sigmal") - 1))
"$cli" check --unit seed=book/src/examples/selfhost-bool-root.sigmal \
    --portable "p=$work/wide-definitions-raw.cbor" \
    --check-steps 500000000 --check-nodes 10000000 \
    < "$work/wide-definitions-conversion.sigmal"
sed 's/value = E.A 7;/value = E.B;/' \
    "$work/wide-definitions-conversion.sigmal" \
    > "$work/wide-definitions-wrong.sigmal"
if cmp -s "$work/wide-definitions-conversion.sigmal" \
    "$work/wide-definitions-wrong.sigmal"; then
    printf '%s\n' 'wide definition mutation missed its target' >&2
    exit 1
fi
if "$cli" check --unit seed=book/src/examples/selfhost-bool-root.sigmal \
    --portable "p=$work/wide-definitions-raw.cbor" \
    --check-steps 500000000 --check-nodes 10000000 \
    < "$work/wide-definitions-wrong.sigmal" \
    > /dev/null 2> "$work/wide-definitions-wrong.err"; then
    printf '%s\n' 'wrong wide definition was accepted' >&2
    exit 1
fi
if ! grep -Fq "<stdin>:$proof_line:" \
    "$work/wide-definitions-wrong.err" || \
    ! grep -Fq 'expression does not have the expected type' \
        "$work/wide-definitions-wrong.err"; then
    cat "$work/wide-definitions-wrong.err" >&2
    printf '%s\n' 'wrong wide definition failed for another reason' >&2
    exit 1
fi
# The old self marker also collided with a call to an earlier function at slot 255.
printf '%s\n' '&{ Nat; } = .seed.core;' > "$work/wide-captured-call.sigmal"
i=0
while [ "$i" -lt 253 ]; do
    printf 'd%s = 0;\n' "$i" >> "$work/wide-captured-call.sigmal"
    i=$((i + 1))
done
cat >> "$work/wide-captured-call.sigmal" <<'SIGMAL'
g = \ (x : Nat) -> Nat = 1;
f = \ (n : Nat) -> Nat = ^ n { Zero => 0; S i => g i; };
f 1
SIGMAL
"$work/retained-parser-caller" \
    < "$work/wide-captured-call.sigmal" \
    > "$work/wide-captured-call-raw.cbor" \
    2> "$work/wide-captured-call.err" || {
    cat "$work/wide-captured-call.err" >&2
    printf '%s\n' 'captured slot 255 call failed' >&2
    exit 1
}
if ! grep -Fq 'retained checked 257 items' "$work/wide-captured-call.err"; then
    cat "$work/wide-captured-call.err" >&2
    printf '%s\n' 'captured slot 255 item count changed' >&2
    exit 1
fi
sed '$d' "$work/wide-captured-call.sigmal" \
    > "$work/wide-captured-call-conversion.sigmal"
cat >> "$work/wide-captured-call-conversion.sigmal" <<'SIGMAL'
checked = .p;
Same = \ (A : $ { 0 }) (x : A) (y : A) -> $ { 0 } = #{
    Refl : Same A x x;
};
proof : Same Nat checked 1 = Same.Refl Nat checked;
proof
SIGMAL
"$cli" check --unit seed=book/src/examples/selfhost-bool-root.sigmal \
    --portable "p=$work/wide-captured-call-raw.cbor" \
    --check-steps 500000000 --check-nodes 10000000 \
    < "$work/wide-captured-call-conversion.sigmal"
# Exercise both sides of the retained checker's maximum definition slot.
printf '%s\n' '&{ Nat; } = .seed.core;' > "$work/wide-boundary.sigmal"
i=0
while [ "$i" -lt 1022 ]; do
    printf 'd%s = 0;\n' "$i" >> "$work/wide-boundary.sigmal"
    i=$((i + 1))
done
printf '%s\n' 'd1021' >> "$work/wide-boundary.sigmal"
"$work/retained-parser-caller" \
    < "$work/wide-boundary.sigmal" \
    > "$work/wide-boundary-raw.cbor" \
    2> "$work/wide-boundary.err" || {
    cat "$work/wide-boundary.err" >&2
    printf '%s\n' 'definition slot 1023 was rejected' >&2
    exit 1
}
if ! grep -Fq 'retained checked 1024 items' "$work/wide-boundary.err"; then
    cat "$work/wide-boundary.err" >&2
    printf '%s\n' 'definition boundary item count changed' >&2
    exit 1
fi
printf '%s' '.p' | "$cli" check --portable \
    "p=$work/wide-boundary-raw.cbor" \
    --check-steps 500000000 --check-nodes 10000000
sed '$d' "$work/wide-boundary.sigmal" \
    > "$work/wide-overflow.sigmal"
printf '%s\n' 'd1022 = 0;' 'd1022' >> "$work/wide-overflow.sigmal"
if "$work/retained-parser-caller" \
    < "$work/wide-overflow.sigmal" \
    > /dev/null 2> "$work/wide-overflow.err"; then
    printf '%s\n' 'definition slot 1024 was accepted' >&2
    exit 1
fi
if ! grep -Fq 'item 1023 status 4 code 2' "$work/wide-overflow.err"; then
    cat "$work/wide-overflow.err" >&2
    printf '%s\n' 'definition overflow failed for another reason' >&2
    exit 1
fi
printf '%s\n' 'self-hosting seed, parser entry, and wide definitions gate passed'
