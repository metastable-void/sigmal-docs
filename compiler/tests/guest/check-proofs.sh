#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 OR MPL-2.0
# Each request boots the same image with fresh compiler state.
set -eu
kernel=${1:?kernel path required}
examples=book/src/examples
work=$(mktemp -d "${TMPDIR:-/tmp}/sigmal-proof.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

reject() {
    message=$1
    shift
    if sh compiler/run-guest.sh "$@" > "$work/out" 2> "$work/err"; then
        echo "unexpected success for $*" >&2
        exit 1
    fi
    test ! -s "$work/out"
    grep -Fq "$message" "$work/err" || { cat "$work/err" >&2; exit 1; }
}

handles=$examples/handles.sigmal
client=$examples/forward-handle.sigmal
sh compiler/run-guest.sh ir forward 1 "$kernel" --unit "handles=$handles" < "$client" > "$work/ir"
grep -Fq 'ret i32 %arg0' "$work/ir"
sed 's/pass moved/pass h/' "$client" > "$work/moved"
reject 'use of a moved handle' check "$kernel" --unit "handles=$handles" < "$work/moved"

generic=$examples/generic-handle.sigmal
specialized=$examples/specialize-handle.sigmal
printf '%s\n' '\ (n : .machine.U32) -> .machine.U32 = .handles.tag (.forward (&{ number = n; }))' > "$work/generic"
sh compiler/run-guest.sh ir forward 1 "$kernel" --unit "handles=$handles" \
    --unit "generic=$generic" --unit "forward=$specialized" < "$work/generic" > "$work/ir"
grep -Fq 'ret i32 %arg0' "$work/ir"
sed 's/pass _ moved/pass _ h/' "$specialized" > "$work/stale-owner"
reject 'use of a moved handle' check "$kernel" --unit "handles=$handles" \
    --unit "generic=$generic" < "$work/stale-owner"

defaults=$examples/owned-default.sigmal
printf '%s\n' '.handles.tag (.forward (&{ number = 42; }))' > "$work/owned"
sh compiler/run-guest.sh ir answer 0 "$kernel" --unit "handles=$handles" \
    --unit "forward=$defaults" < "$work/owned" > "$work/ir"
grep -Fq 'ret i32 42' "$work/ir"
sed 's/^    moved$/    later = tag _; moved/' "$defaults" > "$work/moved"
reject 'use of a moved handle' check "$kernel" --unit "handles=$handles" < "$work/moved"

saved=$examples/save-handle.sigmal
owner=$examples/saved-owner.sigmal
sh compiler/run-guest.sh ir answer 0 "$kernel" --unit "handles=$handles" \
    --unit "saved=$saved" --unit "forward=$owner" < "$work/owned" > "$work/ir"
grep -Fq 'ret i32 42' "$work/ir"
sed 's/next token/wait token/' "$owner" > "$work/stale-call"
reject 'use of a moved handle' check "$kernel" --unit "handles=$handles" \
    --unit "saved=$saved" < "$work/stale-call"

captures=$examples/local-captures.sigmal
sh compiler/run-guest.sh ir answer 0 "$kernel" --unit "handles=$handles" \
    --unit "forward=$captures" < "$work/owned" > "$work/ir"
grep -Fq 'ret i32 42' "$work/ir"
sed 's/take token/take (tag h)/' "$captures" > "$work/stale-capture"
reject 'use of a moved handle' check "$kernel" --unit "handles=$handles" < "$work/stale-capture"

fields=$examples/capture-field.sigmal
sh compiler/run-guest.sh ir answer 0 "$kernel" --unit "handles=$handles" \
    --unit "forward=$fields" < "$work/owned" > "$work/ir"
grep -Fq 'ret i32 42' "$work/ir"
sed 's/take p.mark/take (tag p.handle)/' "$fields" > "$work/stale-field"
reject 'use of a moved handle' check "$kernel" --unit "handles=$handles" < "$work/stale-field"

pairs=$examples/pack-handles.sigmal
forward=$examples/forward-pair.sigmal
printf '%s\n' 'p = .forward (&{ number = 42; }) (&{ number = 7; }); .handles.tag p.left' > "$work/pair-owner"
sh compiler/run-guest.sh ir answer 0 "$kernel" --unit "handles=$handles" \
    --unit "pairs=$pairs" --unit "forward=$forward" < "$work/pair-owner" > "$work/ir"
grep -Fq 'ret i32 42' "$work/ir"
sed 's/pack a b/pack b a/' "$forward" > "$work/swapped"
reject 'promised ownership' check "$kernel" --unit "handles=$handles" \
    --unit "pairs=$pairs" < "$work/swapped"

unpack=$examples/unpack-handles.sigmal
sh compiler/run-guest.sh ir answer 0 "$kernel" --unit "handles=$handles" \
    --unit "pairs=$pairs" --unit "forward=$unpack" < "$work/pair-owner" > "$work/ir"
grep -Fq 'ret i32 42' "$work/ir"
sed 's/p\.right/p.left/' "$unpack" > "$work/alias"
reject 'use of a moved handle' check "$kernel" --unit "handles=$handles" \
    --unit "pairs=$pairs" < "$work/alias"

route=$examples/route-handles.sigmal
for flag in True False; do
    printf '%s\n' "p = .forward (.std.core.Bool.$flag) (&{ number = 42; }) (&{ number = 7; }); .handles.tag p.left" > "$work/routed"
    sh compiler/run-guest.sh ir answer 0 "$kernel" --unit "handles=$handles" \
        --unit "pairs=$pairs" --unit "forward=$route" < "$work/routed" > "$work/ir"
    grep -Fq 'ret i32 42' "$work/ir"
done
sed 's/Reversed y x => pack x y/Reversed y x => pack y x/' "$route" > "$work/wrong-order"
reject 'incompatible grants' check "$kernel" --unit "handles=$handles" \
    --unit "pairs=$pairs" < "$work/wrong-order"

access=$examples/exclusive-borrow.sigmal
reborrow=$examples/reborrow-handle.sigmal
sh compiler/run-guest.sh ir answer 0 "$kernel" --unit "handles=$handles" \
    --unit "access=$access" --unit "forward=$reborrow" < "$work/owned" > "$work/ir"
grep -Fq 'ret i32 42' "$work/ir"
sed 's/read first/read (tag view)/' "$reborrow" > "$work/suspended"
reject 'exclusive borrow is suspended' check "$kernel" --unit "handles=$handles" \
    --unit "access=$access" < "$work/suspended"

check_saved_loan() (
    for flag in True False; do
        expected=$2
        if [ "$flag" = False ]; then expected=$3; fi
        printf '%s\n' "$1 (.std.core.Bool.$flag)" > "$work/loan"
        sh compiler/run-guest.sh ir answer 0 "$kernel" --unit "handles=$handles" \
            --unit "access=$access" --unit "$4" --unit "$5" < "$work/loan" > "$work/ir"
        grep -Fxq "  ret i32 $expected" "$work/ir"
    done
)

windows=$examples/borrow-bytes.sigmal
reader=$examples/read-borrowed-byte.sigmal
sh compiler/run-guest.sh ir payload 'U8->U8' "$kernel" --unit "windows=$windows" \
    --unit "read=$reader" < "$examples/packet-byte.sigmal" > "$work/ir"
grep -Fxq '  ret i8 %arg0' "$work/ir"
sed 's/lend xs 0 2/lend xs 0 3/' "$reader" > "$work/overlap"
reject 'conflicts with a live byte borrow' check "$kernel" \
    --unit "windows=$windows" < "$work/overlap"
sed 's/lookup U8 8 body/lookup U8 8 header/' "$reader" > "$work/outside"
reject 'outside the borrowed byte range' check "$kernel" \
    --unit "windows=$windows" < "$work/outside"

keep=$examples/keep-bytes.sigmal
marker=$examples/read-marker.sigmal
sh compiler/run-guest.sh ir payload 'U8->U8' "$kernel" --unit "windows=$windows" \
    --unit "keep=$keep" --unit "read=$marker" < "$examples/packet-byte.sigmal" > "$work/marker"
cmp "$work/ir" "$work/marker"
sed 's/keep xs 0 4 2 1/keep xs 0 4 4 1/' "$marker" > "$work/too-far"
reject 'result retains bytes the call did not borrow' check "$kernel" \
    --unit "windows=$windows" --unit "keep=$keep" < "$work/too-far"

inspect=$examples/inspect-bytes.sigmal
inspected=$examples/read-inspected-byte.sigmal
sh compiler/run-guest.sh ir payload 'U8->U8' "$kernel" --unit "windows=$windows" \
    --unit "inspect=$inspect" --unit "read=$inspected" < "$examples/packet-byte.sigmal" > "$work/inspected"
cmp "$work/ir" "$work/inspected"
sed 's/gap = lend xs 1 1/gap = lend xs 0 1/' "$inspected" > "$work/held-error"
reject 'conflicts with a live byte borrow' check "$kernel" \
    --unit "windows=$windows" --unit "inspect=$inspect" < "$work/held-error"

child=$examples/reborrow-bytes.sigmal
sh compiler/run-guest.sh ir payload 'U8->U8' "$kernel" --unit "windows=$windows" \
    --unit "read=$child" < "$examples/packet-byte.sigmal" > "$work/child"
cmp "$work/ir" "$work/child"
sed 's/lend body 3 5/lend body 2 6/' "$child" > "$work/held-child"
reject 'conflicts with a live byte borrow' check "$kernel" \
    --unit "windows=$windows" < "$work/held-child"

parts=$examples/record-byte-views.sigmal
sh compiler/run-guest.sh ir payload 'U8->U8' "$kernel" --unit "windows=$windows" \
    --unit "read=$parts" < "$examples/packet-byte.sigmal" > "$work/parts"
cmp "$work/ir" "$work/parts"
sed 's/lend body 2 1/lend body 2 2/' "$parts" > "$work/held-tail"
reject 'conflicts with a live byte borrow' check "$kernel" \
    --unit "windows=$windows" < "$work/held-tail"

field=$examples/borrow-field.sigmal
sh compiler/run-guest.sh ir payload 'U8->U8' "$kernel" --unit "windows=$windows" \
    --unit "read=$field" < "$examples/packet-byte.sigmal" > "$work/field"
cmp "$work/ir" "$work/field"
sed 's/_ = parts.tag;/_ = parts;/' "$field" > "$work/moved-parent"
reject 'releasing the parent conflicts with a live byte borrow' check "$kernel" \
    --unit "windows=$windows" < "$work/moved-parent"

lookup=$examples/lookup-view.sigmal
other=$examples/saved-result.sigmal
check_saved_loan '.other (&{ number = 42; }) (&{ number = 7; })' 7 42 \
    "lookup=$lookup" "other=$other"
sed 's/sample b (tag hit)/sample a (tag hit)/' "$other" > "$work/wrong-source"
reject 'exclusive access conflicts with a live shared view' check "$kernel" --unit "handles=$handles" \
    --unit "access=$access" --unit "lookup=$lookup" < "$work/wrong-source"

try_lend=$examples/try-lend.sigmal
use_loan=$examples/use-loan.sigmal
check_saved_loan '.run (&{ number = 42; })' 42 7 "tryLend=$try_lend" "run=$use_loan"
sed 's/sample child 0/sample parent 0/' "$use_loan" > "$work/conflicting-parent"
reject 'exclusive borrow is suspended' check "$kernel" --unit "handles=$handles" \
    --unit "access=$access" --unit "tryLend=$try_lend" < "$work/conflicting-parent"

take=$examples/try-take.sigmal
recover=$examples/recover-handle.sigmal
field=$examples/recover-field.sigmal
for flag in True False; do
    printf '%s\n' ".handles.tag (.recover (&{ number = 42; }) (.std.core.Bool.$flag))" > "$work/recover"
    sh compiler/run-guest.sh ir answer 0 "$kernel" --unit "handles=$handles" \
        --unit "tryTake=$take" --unit "recover=$recover" < "$work/recover" > "$work/ir"
    grep -Fxq '  ret i32 42' "$work/ir"
    call="p = .recover (.std.core.Bool.$flag) (&{ number = 42; }) (&{ number = 7; });"
    for key in left right; do
        case $key in left) expected=42 ;; right) expected=7 ;; esac
        printf '%s\n' "$call .handles.tag p.$key" > "$work/recover"
        sh compiler/run-guest.sh ir answer 0 "$kernel" --unit "handles=$handles" \
            --unit "pairs=$pairs" --unit "tryTake=$take" --unit "recover=$field" < "$work/recover" > "$work/ir"
        grep -Fxq "  ret i32 $expected" "$work/ir"
    done
done
sed 's/pass taken/pass h/' "$recover" > "$work/stale-on-success"
reject 'use of a moved handle' check "$kernel" --unit "handles=$handles" \
    --unit "tryTake=$take" < "$work/stale-on-success"

optional=$examples/optional-view.sigmal
reader=$examples/read-option.sigmal
check_saved_loan '.read (&{ number = 42; })' 42 0 "lookup=$optional" "read=$reader"
printf '%s\n' '\ (n : .machine.U32) (flag : .std.core.Bool) -> .machine.U32 = .read (&{ number = n; }) flag' > "$work/read-option"
sh compiler/run-guest.sh ir get 'U32,Bool->U32' "$kernel" --unit "handles=$handles" \
    --unit "access=$access" --unit "lookup=$optional" --unit "read=$reader" < "$work/read-option" > "$work/ir"
grep -Fq 'select i1 %arg1, i32 %arg0, i32 0' "$work/ir"
sed 's/tag view/sample entry 0/' "$reader" > "$work/conflicting-view"
reject 'exclusive access conflicts with a live shared view' check "$kernel" --unit "handles=$handles" \
    --unit "access=$access" --unit "lookup=$optional" < "$work/conflicting-view"

choose=$examples/view-chooser.sigmal
keep=$examples/keep-handle.sigmal
printf '%s\n' '.handles.tag (.keep (&{ number = 42; }) (&{ number = 3; }))' > "$work/pair"
sh compiler/run-guest.sh ir answer 0 "$kernel" --unit "handles=$handles" \
    --unit "choose=$choose" --unit "keep=$keep" < "$work/pair" > "$work/ir"
grep -Fq 'ret i32 42' "$work/ir"
sed 's/\.choose b b/.choose b a/' "$keep" > "$work/conflict"
reject 'live shared view' check "$kernel" --unit "handles=$handles" \
    --unit "choose=$choose" < "$work/conflict"

walk=$examples/recursive-transfer.sigmal
printf '%s\n' '&{ List; Nat; } = .std.core;' \
    'xs = List.Cons Nat 1 (List.Nil Nat);' \
    '.handles.tag (.walk xs (&{ number = 42; }))' > "$work/walk"
sh compiler/run-guest.sh ir answer 0 "$kernel" --unit "handles=$handles" \
    --unit "walk=$walk" < "$work/walk" > "$work/ir"
grep -Fq 'ret i32 42' "$work/ir"
sed 's/keep tail (pass h)/{ m = keep tail h; pass h }/' "$walk" > "$work/stale"
reject 'use of a moved handle' check "$kernel" --unit "handles=$handles" < "$work/stale"

identity_claim=$examples/identity-claim.sigmal
theorem=$examples/closed-identity.sigmal
printf '.claim' > "$work/request"
printf '.theorem' > "$work/entry"
sh compiler/run-guest.sh check "$kernel" < /dev/null > "$work/out"
test ! -s "$work/out"
sh compiler/run-guest.sh check "$kernel" --unit "theorem=$theorem" < "$work/entry" > "$work/out"
test ! -s "$work/out"
reject 'missing compile unit' check "$kernel" < "$work/entry"
reject 'missing compile unit' prove "$kernel" < "$work/entry"
sh compiler/run-guest.sh prove "$kernel" --unit "theorem=$theorem" < "$work/entry" > "$work/proof"
if [ "$#" -ge 2 ]; then
    "$2" prove < "$theorem" > "$work/host"
    cmp "$work/proof" "$work/host"
fi
sh compiler/run-guest.sh replay "$identity_claim" "$kernel" < "$work/proof" > "$work/out"
test ! -s "$work/out"
printf '$ { 0 }' > "$work/wrong"
reject 'proof claim differs' replay "$work/wrong" "$kernel" < "$work/proof"
reject 'truncated input' replay "$identity_claim" "$kernel" < /dev/null

sites=$examples/nominal-sites.sigmal
sh compiler/run-guest.sh interface "$kernel" < "$sites" > "$work/sites"
if [ "$#" -ge 2 ]; then
    "$2" interface < "$sites" | cmp - "$work/sites"
fi
printf '%s\n' 'x : .p.shared.first = &{ value = 42; }; y : .p.shared.second = x; y.value' > "$work/use"
sh compiler/run-guest.sh prove "$kernel" --unit "p=$sites" --interface "p=$work/sites" \
    < "$work/use" > "$work/result"
printf '42' | sh compiler/run-guest.sh prove "$kernel" | cmp - "$work/result"
reject 'interface differs' prove "$kernel" --unit "p=$sites" --interface "p=$work/result" < "$work/use"

# Open all thirteen exports in a fresh guest and compare with direct use.
{
    sed '/^:: ANCHOR_END: interface/,$d' "$examples/core-prelude.sigmal"
    printf '%s\n' Prelude
} > "$work/prelude-claim"
printf '%s\n' .std.core.prelude | sh compiler/run-guest.sh prove "$kernel" > "$work/prelude"
sed 's/\.std\.core\.prelude/.base/' "$examples/core-prelude.sigmal" |
    sh compiler/run-guest.sh prove "$kernel" --unit "base=$work/prelude-claim" \
        --evidence "base=$work/prelude" > "$work/client"
sh compiler/run-guest.sh prove "$kernel" < "$examples/core-prelude.sigmal" > "$work/direct"
cmp "$work/direct" "$work/client"
sed 's/NatSym : Nat/NatSym : Text/' "$work/prelude-claim" > "$work/wrong"
reject 'proof claim differs' replay "$work/wrong" "$kernel" < "$work/prelude"

# The next boot gets only the caller's claim and the previous boot's package.
sh compiler/run-guest.sh prove "$kernel" < "$examples/twice.sigmal" > "$work/twice"
sh compiler/run-guest.sh ir addTwo 1 "$kernel" --unit "twice=$examples/twice-claim.sigmal" \
    --evidence "twice=$work/twice" < "$examples/twice-client.sigmal" > "$work/from-proof"
sh compiler/run-guest.sh ir addTwo 1 "$kernel" < "$examples/add-two.sigmal" > "$work/direct"
cmp "$work/direct" "$work/from-proof"
sh compiler/run-guest.sh ir addTwo 1 "$kernel" --portable "twice=$work/twice" \
    < "$examples/twice-client.sigmal" > "$work/from-portable"
cmp "$work/direct" "$work/from-portable"
reject 'proof claim differs' ir addTwo 1 "$kernel" --unit "twice=$work/wrong" \
    --evidence "twice=$work/twice" < "$examples/twice-client.sigmal"
echo 'A new guest imported twice, reproduced addTwo and rejected a different claim.'

# Publish the arithmetic itself, with both calls still open.
printf '.machine.U32 -> .machine.U32' > "$work/word-type"
sh compiler/run-guest.sh prove-library "$kernel" < "$examples/add-two.sigmal" > "$work/add"
printf '.add' | sh compiler/run-guest.sh ir addTwo 1 "$kernel" --unit "add=$work/word-type" \
    --evidence "add=$work/add" > "$work/from-add"
cmp "$work/direct" "$work/from-add"
printf '.machine.U32 -> .machine.I32' > "$work/wrong-word"
reject 'proof claim differs' replay "$work/wrong-word" "$kernel" < "$work/add"
echo 'Imported addTwo with both additions and rejected the signed result type.'

# Leave both factors in the package to exercise the full checked multiplication.
{
    printf '\210\154sigmal-proof\003\145first\200\201\202\147profile\143U64\200\202\012\000'
    printf '\203\005\203\005\202\025\151wrapMul64'
    for operand in 1 2; do
        printf '\203\023\203\003\030\100\000\033\377\377\377\377\377\377\377\377'
    done
} > "$work/mul"
printf '.machine.U64' > "$work/u64"
printf '.product' | sh compiler/run-guest.sh prove "$kernel" \
    --unit "product=$work/u64" --evidence "product=$work/mul" > "$work/product"
printf 'one : .machine.U64 = 1; one' | sh compiler/run-guest.sh prove "$kernel" > "$work/one"
cmp "$work/product" "$work/one"

# The guest publishes the definition, then another boot pins its exact bytes.
twice_claim=$examples/twice-claim.sigmal
twice_digest=2dab2175bff1a4bac440acd006391760a839366394d82ef52455e474f54f87b5
sh compiler/run-guest.sh prove-library "$kernel" < "$examples/twice.sigmal" > "$work/lib"
sh compiler/run-guest.sh proof-reference "$twice_claim" "$kernel" < "$work/lib" > "$work/ref"
if [ "$#" -ge 2 ]; then
    "$2" prove-library < "$examples/twice.sigmal" > "$work/host"
    cmp "$work/lib" "$work/host"
    "$2" proof-reference "$twice_claim" < "$work/lib" > "$work/host"
    cmp "$work/ref" "$work/host"
fi
sh compiler/run-guest.sh ir addTwo 1 "$kernel" --unit "twice=$twice_claim" \
    --evidence "twice=$work/ref" --package "$twice_digest=$work/lib" \
    < "$examples/twice-client.sigmal" > "$work/from-ref"
cmp "$work/direct" "$work/from-ref"
reject 'proof claim differs' proof-reference "$work/wrong" "$kernel" < "$work/lib"
reject 'exported proof-library definition' proof-reference "$twice_claim" "$kernel" < "$work/twice"
reject 'digest differs' replay "$twice_claim" "$kernel" --package "$twice_digest=$work/twice" < "$work/ref"
echo 'Separate boots produced a library and its reference and checked the pinned definition.'

# Keep the conversion open until the next boot supplies the machine word.
printf '.machine.U32 -> .machine.U8' > "$work/byte-type"
printf '.machine.lowByte' | sh compiler/run-guest.sh prove-library "$kernel" > "$work/byte"
printf '%s' '\ (x : .machine.U32) -> .machine.U32 = .machine.widen (.byte x)' |
    sh compiler/run-guest.sh ir extract 1 "$kernel" --unit "byte=$work/byte-type" \
        --evidence "byte=$work/byte" > "$work/extract"
grep -Fq 'trunc i32 %arg0 to i8' "$work/extract"
grep -Fq 'zext i8 ' "$work/extract"
printf '.machine.U32 -> .machine.I8' > "$work/signed"
reject 'proof claim differs' replay "$work/signed" "$kernel" < "$work/byte"
echo 'Imported lowByte on a fresh boot and rejected a signed result type.'

# The 42 input files alone exceed the default 32 fw_cfg file slots.
(
    set --
    i=0
    while [ "$i" -lt 20 ]; do
        i=$((i + 1))
        set -- "$@" --unit "b$i=$work/byte-type" --evidence "b$i=$work/byte"
        printf '_ = .b%s; ' "$i" >> "$work/many"
    done
    printf '.machine.widenI8' | sh compiler/run-guest.sh prove-library "$kernel" > "$work/extend"
    printf '.machine.I8 -> .machine.I32' > "$work/extend-type"
    printf '.machine.toBitsI32 (.extend (.machine.fromBitsI8 (.b20 384)))' >> "$work/many"
    set -- "$@" --unit "extend=$work/extend-type"
    sh compiler/run-guest.sh ir answer 0 "$kernel" "$@" --evidence "extend=$work/extend" \
        < "$work/many" > "$work/result"
    grep -Fxq '  ret i32 4294967168' "$work/result"
    reject 'proof claim differs' ir answer 0 "$kernel" "$@" --evidence "extend=$work/byte" < "$work/many"
)

# Replay at the last source block depth. The CBOR body applies the identity
# on $ { 1 } repeatedly to $ { 0 }. One more application exceeds depth 80.
printf '$ { 1 }' > "$work/type"
client=.t
i=0
while [ "$i" -lt 29 ]; do client="{ $client }"; i=$((i + 1)); done
printf '%s\n' "$client" > "$work/deep-client"
for depth in 79 80; do
    {
        printf '\210\154sigmal-proof\001\145first\200\200\200\202\002\001'
        i=0
        while [ "$i" -lt "$depth" ]; do
            printf '\203\005\203\004\202\002\001\202\000\000'
            i=$((i + 1))
        done
        printf '\202\002\000'
    } > "$work/deep"
    if [ "$depth" = 79 ]; then
        sh compiler/run-guest.sh check "$kernel" --unit "t=$work/type" \
            --evidence "t=$work/deep" < "$work/deep-client"
    else
        reject 'normalization depth limit' check "$kernel" --unit "t=$work/type" \
            --evidence "t=$work/deep" < "$work/deep-client"
    fi
done

# The profile supplies the same nominal Nat on both boots. A structural
# copy with the same two constructors cannot stand in for the claim.
sh compiler/run-guest.sh prove "$kernel" < "$examples/zero-left.sigmal" > "$work/zero"
if [ "$#" -ge 2 ]; then
    "$2" prove < "$examples/zero-left.sigmal" > "$work/host"
    cmp "$work/zero" "$work/host"
fi
sh compiler/run-guest.sh replay "$examples/zero-left-claim.sigmal" "$kernel" < "$work/zero"
sed 's/\.std\.core\.Nat/#{ Zero; S(n : Nat); }/; s/add 0/add Nat.Zero/' \
    "$examples/zero-left-claim.sigmal" > "$work/copy"
reject 'proof claim differs' replay "$work/copy" "$kernel" < "$work/zero"

# Both halves must agree with a full page at every starting address.
page=$examples/page-advance-claim.sigmal
sh compiler/run-guest.sh prove "$kernel" < "$examples/page-advance-proof.sigmal" > "$work/page"
if [ "$#" -ge 2 ]; then
    "$2" prove < "$examples/page-advance-proof.sigmal" > "$work/host"
    cmp "$work/page" "$work/host"
fi
sh compiler/run-guest.sh replay "$page" "$kernel" < "$work/page"
sed 's/4096/4095/' "$page" > "$work/short"
reject 'proof claim differs' replay "$work/short" "$kernel" < "$work/page"
echo 'Replayed two 2048-byte advances and rejected a 4095-byte page.'

# The same signature can describe a different function. Replay must
# resolve the caller's copy before comparing the two claims.
copy=$examples/captured-list.sigmal
law=$examples/captured-list-law-claim.sigmal
sh compiler/run-guest.sh prove "$kernel" --unit "copy=$copy" < "$examples/captured-list-law.sigmal" > "$work/law"
sh compiler/run-guest.sh replay "$law" "$kernel" --unit "copy=$copy" < "$work/law"
sed 's/(copy A rest)/((make A).Empty)/' "$copy" > "$work/drop"
reject 'proof claim differs' replay "$law" "$kernel" --unit "copy=$work/drop" < "$work/law"

# Replay the exported function at the two large arguments in the claim.
offset=$examples/wide-offset-claim.sigmal
sh compiler/run-guest.sh prove "$kernel" --unit "claim=$offset" \
    < "$examples/wide-offset-proof.sigmal" > "$work/offset"
if [ "$#" -ge 2 ]; then
    "$2" prove --unit "claim=$offset" < "$examples/wide-offset-proof.sigmal" > "$work/host"
    cmp "$work/offset" "$work/host"
fi
sh compiler/run-guest.sh replay "$offset" "$kernel" < "$work/offset"
sed 's/_0002;/_0003;/' "$offset" > "$work/wrong-offset"
reject 'proof claim differs' replay "$work/wrong-offset" "$kernel" < "$work/offset"
echo 'Replayed a three-byte stride above 2^128 and rejected the next offset.'

# Compare lowBits on -1 with the final position obtained by induction.
last=$examples/last-byte-claim.sigmal
sh compiler/run-guest.sh prove "$kernel" < "$examples/last-byte-proof.sigmal" > "$work/last"
if [ "$#" -ge 2 ]; then
    "$2" prove < "$examples/last-byte-proof.sigmal" > "$work/host"
    cmp "$work/last" "$work/host"
fi
sh compiler/run-guest.sh replay "$last" "$kernel" < "$work/last"
sed 's/byte = last 255;/byte = Fin.First 255;/' "$last" > "$work/first"
reject 'proof claim differs' replay "$work/first" "$kernel" < "$work/last"
echo 'Replayed the low byte of -1 as the last position in Fin 256 and rejected the first.'

# The bound and the position exceed the guest's word size.
top=$examples/last-position-claim.sigmal
sh compiler/run-guest.sh prove "$kernel" < "$examples/last-position-proof.sigmal" > "$work/top"
if [ "$#" -ge 2 ]; then
    "$2" prove < "$examples/last-position-proof.sigmal" > "$work/host"
    cmp "$work/top" "$work/host"
fi
sh compiler/run-guest.sh replay "$top" "$kernel" < "$work/top"
sed 's/Eq (Fin (Nat.S mask)) top top/Eq (Fin (Nat.S mask)) top (Fin.First mask)/' "$top" > "$work/first-wide"
reject 'proof claim differs' replay "$work/first-wide" "$kernel" < "$work/top"
echo 'Replayed the last of 2^257 positions and rejected the first at the same bound.'

# Check both sides of a bound that is one more than 2^128.
range=$examples/index-range-claim.sigmal
sh compiler/run-guest.sh prove "$kernel" < "$examples/index-range-proof.sigmal" > "$work/range"
if [ "$#" -ge 2 ]; then
    "$2" prove < "$examples/index-range-proof.sigmal" > "$work/host"
    cmp "$work/range" "$work/host"
fi
sh compiler/run-guest.sh replay "$range" "$kernel" < "$work/range"
sed 's/outside : Eq miss miss/outside : Eq hit hit/' "$range" > "$work/past-end"
reject 'proof claim differs' replay "$work/past-end" "$kernel" < "$work/range"
echo 'Replayed Ok at 2^128 and Err at the end of the range.'

# Export both general proofs from a dependency. A fresh VM has only the claim.
laws=$examples/index-laws-claim.sigmal
source_unit=laws=$examples/vector-lookup-proof.sigmal
sh compiler/run-guest.sh prove "$kernel" --unit "$source_unit" \
    < "$examples/index-laws-proof.sigmal" > "$work/index-laws"
if [ "$#" -ge 2 ]; then
    "$2" prove --unit "$source_unit" < "$examples/index-laws-proof.sigmal" > "$work/host"
    cmp "$work/index-laws" "$work/host"
fi
sh compiler/run-guest.sh replay "$laws" "$kernel" < "$work/index-laws"
sed 's/(rank n i)/0/' "$laws" > "$work/drop-index"
reject 'proof claim differs' replay "$work/drop-index" "$kernel" < "$work/index-laws"
echo 'Replayed both index laws and rejected the claim that every position has rank zero.'

# Export a page checker before its caller supplies the byte offset.
page_index=$examples/page-index-claim.sigmal
sh compiler/run-guest.sh prove "$kernel" < "$examples/page-index-proof.sigmal" > "$work/page-index"
if [ "$#" -ge 2 ]; then
    "$2" prove < "$examples/page-index-proof.sigmal" > "$work/host"
    cmp "$work/page-index" "$work/host"
fi
sh compiler/run-guest.sh replay "$page_index" "$kernel" < "$work/page-index"
sed 's/Fin.Next 65535 p/Fin.First 65535/' "$page_index" > "$work/reset-index"
reject 'proof claim differs' replay "$work/reset-index" "$kernel" < "$work/page-index"
echo 'Replayed the page checker for every offset and rejected a step that resets to zero.'

# Check the rounding equations in the guest, including both components.
sh compiler/run-guest.sh check "$kernel" --unit "Add=$examples/add-dictionary.sigmal" \
    --unit "binary32=$examples/binary32-add.sigmal" --unit "times=$examples/binary32-multiply.sigmal" \
    --unit "complexArithmetic=$examples/complex-arithmetic.sigmal" --unit "products=$examples/complex-float32.sigmal" \
    < "$examples/binary32-product-proof.sigmal"
echo 'Checked the binary32 midpoints and the separately rounded complex product.'

# The recipient checks the computed bytes without the producer's encoder.
encoder=$examples/c-string.sigmal
label=$examples/label-claim.sigmal
sh compiler/run-guest.sh prove "$kernel" --unit "wire=$encoder" < "$examples/label-proof.sigmal" > "$work/label"
if [ "$#" -ge 2 ]; then
    "$2" prove --unit "wire=$encoder" < "$examples/label-proof.sigmal" > "$work/host"
    cmp "$work/label" "$work/host"
fi
sh compiler/run-guest.sh replay "$label" "$kernel" < "$work/label"
sed 's/\\xff\\0/\\xff/' "$label" > "$work/no-zero"
reject 'proof claim differs' replay "$work/no-zero" "$kernel" < "$work/label"
echo 'Replayed text, a C string and its encoded bytes. Rejected a missing terminator.'

# Keep the producer's list and byte conversions out of the receiving guest.
for name in list byte-string; do
    proof=$examples/$name-proof.sigmal
    claim=$examples/$name-claim.sigmal
    sh compiler/run-guest.sh prove "$kernel" < "$proof" > "$work/$name"
    if [ "$#" -ge 2 ]; then
        "$2" prove < "$proof" > "$work/host"
        cmp "$work/$name" "$work/host"
    fi
    sh compiler/run-guest.sh replay "$claim" "$kernel" < "$work/$name"
    case $name in
        list) sed 's/(step b x)/b/' "$claim" > "$work/wrong-law" ;;
        byte-string) sed 's/(toU8 x)/0/' "$claim" > "$work/wrong-law" ;;
    esac
    reject 'proof claim differs' replay "$work/wrong-law" "$kernel" < "$work/$name"
done
echo 'Replayed list and vector round trips, fold order and prepending an arbitrary octet.'

# Check the encoder for an arbitrary input, including the recursive tail.
contract=$examples/encoder-claim.sigmal
sh compiler/run-guest.sh prove "$kernel" --unit "wire=$encoder" --unit "contract=$contract" \
    < "$examples/encoder-proof.sigmal" > "$work/encoder"
if [ "$#" -ge 2 ]; then
    "$2" prove --unit "wire=$encoder" --unit "contract=$contract" \
        < "$examples/encoder-proof.sigmal" > "$work/host"
    cmp "$work/encoder" "$work/host"
fi
sh compiler/run-guest.sh replay "$contract" "$kernel" < "$work/encoder"
sed 's/cons (Fin.First 255) (List.Nil Octet)/List.Nil Octet/' "$contract" > "$work/unterminated"
reject 'proof claim differs' replay "$work/unterminated" "$kernel" < "$work/encoder"
echo 'Checked the encoder for every C string and rejected a missing terminator in the base case.'

# Check the rational arithmetic here and replay only the two signed fractions.
(
    host=${2-}
    claim=$examples/complex-division-claim.sigmal
    set -- --unit "Add=$examples/add-dictionary.sigmal" --unit "complexArithmetic=$examples/complex-arithmetic.sigmal" \
        --unit "integers=$examples/signed-arithmetic.sigmal" --unit "rationalOps=$examples/rational-operations.sigmal" \
        --unit "divide=$examples/complex-division.sigmal" --unit "claim=$claim"
    sh compiler/run-guest.sh prove "$kernel" "$@" < "$examples/complex-division-proof.sigmal" > "$work/fifths"
    if [ -n "$host" ]; then
        "$host" prove "$@" < "$examples/complex-division-proof.sigmal" > "$work/host"
        cmp "$work/fifths" "$work/host"
    fi
    sh compiler/run-guest.sh replay "$claim" "$kernel" < "$work/fifths"
    sed 's/Int\.NegativeStep 1/Int.Nonnegative 2/' "$claim" > "$work/conjugate"
    reject 'proof claim differs' replay "$work/conjugate" "$kernel" < "$work/fifths"
)
echo 'Replayed 1/5 - 2i/5 and rejected the opposite imaginary sign.'

# The caller supplies the fold implementations again on replay.
(
    host=${2-}
    set -- --unit "vector=$examples/vector-family.sigmal" --unit "revInto=$examples/vector-reverse.sigmal" \
        --unit "left=$examples/fold-left.sigmal" --unit "right=$examples/fold-right.sigmal"
    proof=$examples/reverse-fold-proof.sigmal
    claim=$examples/reverse-fold-claim.sigmal
    sh compiler/run-guest.sh prove "$kernel" "$@" < "$proof" > "$work/order"
    if [ -n "$host" ]; then
        "$host" prove "$@" < "$proof" > "$work/host"
        cmp "$work/order" "$work/host"
    fi
    sh compiler/run-guest.sh replay "$claim" "$kernel" "$@" < "$work/order"
    sed 's/step b x/b/' "$claim" > "$work/skip"
    reject 'proof claim differs' replay "$work/skip" "$kernel" "$@" < "$work/order"

    set -- "$@" --unit "order=$proof"
    writer=$examples/reverse-print.sigmal
    sh compiler/run-guest.sh check "$kernel" "$@" < "$writer"
    sed 's/acc prefix/acc empty/' "$writer" > "$work/drop-prefix"
    reject 'expression does not have the expected type' check "$kernel" "$@" < "$work/drop-prefix"
)
echo 'Replayed the reverse fold proof and rejected a writer that drops the prefix.'

# Count attempted writes even when the handler refuses the next byte.
greeting=$examples/greeting.sigmal
writes=$examples/greeting-proof.sigmal
sh compiler/run-guest.sh prove "$kernel" --unit "greeting=$greeting" < "$writes" > "$work/writes"
if [ "$#" -ge 2 ]; then
    "$2" prove --unit "greeting=$greeting" < "$writes" > "$work/host"
    cmp "$work/writes" "$work/host"
fi
# A vector fold must make the same requests, including on short writes.
sh compiler/run-guest.sh prove "$kernel" --unit "greeting=$examples/vector-greeting.sigmal" \
    < "$writes" > "$work/vector-writes"
cmp "$work/writes" "$work/vector-writes"
sed 's/False => done 1/False => done 42/' "$greeting" > "$work/ignore-error"
reject 'expression does not have the expected type' prove "$kernel" \
    --unit "greeting=$work/ignore-error" < "$writes"

# A void writer must still flush after exactly one send.
(
    route=$examples/route-byte.sigmal
    printf '.trace.Claim\n' > "$work/route.claim"
    set -- --unit "trace=$examples/route-byte-trace.sigmal"
    sh compiler/run-guest.sh prove "$kernel" "$@" --unit "route=$route" \
        < "$examples/route-byte-proof.sigmal" > "$work/route.proof"
    sh compiler/run-guest.sh replay "$work/route.claim" "$kernel" "$@" --unit "route=$route" \
        < "$work/route.proof"
    sed 's/io.flush done/done ack/' "$route" > "$work/unflushed"
    reject 'proof claim differs' replay "$work/route.claim" "$kernel" "$@" \
        --unit "route=$work/unflushed" < "$work/route.proof"
    echo 'Replayed the byte writer proof and rejected a missing flush.'
)

# Recheck both trace laws against the verifier's copy of the logger.
logger=$examples/log-sample.sigmal
laws=$examples/log-sample-claim.sigmal
sh compiler/run-guest.sh prove "$kernel" --unit "logSample=$logger" \
    < "$examples/log-sample-proof.sigmal" > "$work/logger"
if [ "$#" -ge 2 ]; then
    "$2" prove --unit "logSample=$logger" < "$examples/log-sample-proof.sigmal" > "$work/host"
    cmp "$work/logger" "$work/host"
fi
sh compiler/run-guest.sh replay "$laws" "$kernel" --unit "logSample=$logger" < "$work/logger"
sed 's/io.readSample channel slot save/io.lastSample channel save/' "$logger" > "$work/stale"
reject 'proof claim differs' replay "$laws" "$kernel" --unit "logSample=$work/stale" < "$work/logger"

# The generic proof knows neither the executable's operation nor the reply.
(
    host=${2-}
    set -- --unit "api=$examples/revision-api.sigmal" --unit "entry=$examples/revision-entry.sigmal" \
        --unit "trace=$examples/revision-trace.sigmal"
    printf 'n : .api.U32 = 100; n' > "$work/old"
    printf 'n : .api.U32 = 200; n' > "$work/new"
    law=$examples/revision-proof.sigmal
    claim=$examples/revision-claim.sigmal
    answer=$examples/revision-answer.sigmal
    sh compiler/run-guest.sh prove "$kernel" "$@" --unit "bias=$work/old" < "$law" > "$work/all"
    if [ -n "$host" ]; then
        "$host" prove "$@" --unit "bias=$work/old" < "$law" > "$work/host"
        cmp "$work/all" "$work/host"
    fi
    sh compiler/run-guest.sh replay "$claim" "$kernel" "$@" --unit "bias=$work/old" \
        --unit "answer=$answer" < "$work/all"
    reject 'proof claim differs' replay "$claim" "$kernel" "$@" --unit "bias=$work/new" \
        --unit "answer=$answer" < "$work/all"
    sed 's/wrapAdd/wrapSub/' "$answer" > "$work/sub"
    reject 'expression does not have the expected type' replay "$claim" "$kernel" "$@" \
        --unit "bias=$work/old" --unit "answer=$work/sub" < "$work/all"

    set -- "$@" --unit "bias=$work/old"
    for pair in 7:107 4294967295:99; do
        printf '.law (.machine.wrapAdd) %s' "${pair%:*}" > "$work/apply"
        printf '&{ ... } = .trace; Eq (run (.answer) %s) (Trace.Call (Trace.Done %s))' \
            "${pair%:*}" "${pair#*:}" > "$work/expected"
        sh compiler/run-guest.sh prove "$kernel" "$@" --unit "law=$law" < "$work/apply" > "$work/one"
        if [ -n "$host" ]; then
            "$host" prove "$@" --unit "law=$law" < "$work/apply" > "$work/host"
            cmp "$work/one" "$work/host"
        fi
        sh compiler/run-guest.sh replay "$work/expected" "$kernel" "$@" \
            --unit "answer=$answer" < "$work/one"
    done
)
echo 'Replayed the trace for every reply and checked wrapping at U32 maximum.'

# Changing one bit in the requested NaN must change the claim.
printf '%s\n' 'F = .machine.Float64; x = .machine.fromBits64 0x7ff8000000000042;' \
    'Eq = \ (a : F) (b : F) -> $ { 0 } = #{ Refl : Eq a a; };' > "$work/float"
{ cat "$work/float"; echo 'Eq.Refl x'; } | sh compiler/run-guest.sh prove "$kernel" > "$work/nan"
{ cat "$work/float"; echo 'Eq x x'; } > "$work/same"
sh compiler/run-guest.sh replay "$work/same" "$kernel" < "$work/nan"
sed 's/0042/0043/' "$work/same" > "$work/other"
reject 'proof claim differs' replay "$work/other" "$kernel" < "$work/nan"
echo 'Replayed the logger trace laws and preserved the Float64 NaN payload.'

# Growing the term table during export used to exhaust the 8 MiB heap.
countdown=$examples/saturating-countdown.sigmal
counts=$examples/countdown-proof.sigmal
edges=$examples/saturating-countdown-proof.sigmal
claim_counts=$examples/saturating-countdown-claim.sigmal
sh compiler/run-guest.sh prove "$kernel" --unit "countdown=$countdown" --unit "counts=$counts" \
    < "$edges" > "$work/counts"
if [ "$#" -ge 2 ]; then
    "$2" prove --unit "countdown=$countdown" --unit "counts=$counts" < "$edges" > "$work/host"
    cmp "$work/counts" "$work/host"
fi
sh compiler/run-guest.sh replay "$claim_counts" "$kernel" \
    --unit "countdown=$countdown" --unit "counts=$counts" < "$work/counts"
sed 's/True => k 0;/True => ops.mix 0 0 k;/' "$countdown" > "$work/extra"
reject 'proof claim differs' replay "$claim_counts" "$kernel" \
    --unit "countdown=$work/extra" --unit "counts=$counts" < "$work/counts"
echo 'Replayed both countdown proofs and rejected an extra subtraction.'

# A digest selects a proof dependency. Only the claim uses source names.
digest=1a6522f56361327ec22f91c712376f64ba83a3de720e7cd5145cac43edc34c18
client=$examples/identity-client.cbor
library=$digest=$examples/identity-library.cbor
sh compiler/run-guest.sh replay "$work/request" "$kernel" --unit "claim=$identity_claim" \
    --package "$library" < "$client" > "$work/out"
test ! -s "$work/out"
reject 'missing proof import' replay "$identity_claim" "$kernel" --unit "$library" < "$client"
reject 'digest differs' replay "$identity_claim" "$kernel" --package "$digest=$work/proof" < "$client"
reject 'duplicate proof package digest' replay "$identity_claim" "$kernel" \
    --package "$library" --package "$library" < "$client"
reject 'expected 64 hex digits' replay "$identity_claim" "$kernel" --package "ab=$identity_claim" < "$client"

consumer=$examples/imported-identity.sigmal
sh compiler/run-guest.sh ir addTwo 1 "$kernel" --unit "theorem=$theorem" < "$consumer" > "$work/plain"
sh compiler/run-guest.sh ir addTwo 1 "$kernel" --unit "theorem=$identity_claim" \
    --evidence "theorem=$client" --package "$library" < "$consumer" > "$work/split"
cmp "$work/plain" "$work/split"
# A claim and its final proof can each request the same library.
printf '%s\n' '^ .theorem { Refl => .claim; }' > "$work/shared"
sh compiler/run-guest.sh replay "$work/shared" "$kernel" --unit "claim=$identity_claim" \
    --unit "theorem=$identity_claim" --evidence "theorem=$client" --package "$library" < "$client"
reject "missing proof import $digest" ir addTwo 1 "$kernel" \
    --unit "theorem=$identity_claim" --evidence "theorem=$client" < "$consumer"
reject 'digest differs' ir addTwo 1 "$kernel" --unit "theorem=$identity_claim" \
    --evidence "theorem=$client" --package "$digest=$work/proof" < "$consumer"
echo 'A source client matched a proof with a pinned library and rejected substituted bytes.'

# Repeating the field name in the claim and evidence takes the proof
# past 4096 bytes even though each source is smaller.
key=$(printf 'k%03000d' 0)
printf 'V = #{ Off; On; }; &{ %s = V.On; }' "$key" | \
    sh compiler/run-guest.sh prove "$kernel" > "$work/large"
test "$(wc -c < "$work/large")" -gt 4096
printf 'V = #{ Off; On; }; &{ %s : V; }' "$key" > "$work/claim"
sh compiler/run-guest.sh replay "$work/claim" "$kernel" < "$work/large"
# The claim and its dependencies have the same limit as other source units.
printf '%1048576s' '.claim' > "$work/oversize"
sh compiler/run-guest.sh replay "$work/oversize" "$kernel" --unit "claim=$identity_claim" < "$work/proof"
printf 'x' >> "$work/oversize"
reject 'source byte limit exceeded' replay "$work/oversize" "$kernel" < "$work/proof"
# A closed proof never requests this import. The same bytes fail as a
# required import and as a root, before the checker decodes that package.
sh compiler/run-guest.sh replay "$identity_claim" "$kernel" --package "$digest=$work/oversize" < "$work/proof"
reject 'resolver input byte limit exceeded' replay "$identity_claim" "$kernel" \
    --package "$digest=$work/oversize" < "$client"
reject 'package byte limit exceeded' replay "$identity_claim" "$kernel" < "$work/oversize"
echo 'Checked source, exported evidence and replayed closed and imported proofs across boots.'
