#!/bin/sh
set -eu

examples=$(CDPATH= cd -P "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/sigmal-identity.XXXXXXXX")
trap 'rm -rf "$work"' 0
trap 'exit 1' HUP INT TERM
cp "$examples"/*.agda "$work/"
cd "$work"
rustc --edition=2021 -Dwarnings "$examples/read-identity.rs" -o read-identity
cc -std=c11 -O2 -Wall -Wextra -Werror -c "$examples/check-reader-location.c" -o reader-host.o
rustc --edition=2021 -Dwarnings --test --cfg c_reader_test -C link-arg=reader-host.o \
    "$examples/read-identity.rs" -o check-reader
./check-reader
source_unit=$examples/closed-identity.sigmal

# Keep the consumer's claim fixed while changing the producer.
sed -e '/^identity = /s/A/Unary/g' -e '/^identity = /s/x/value/g' "$source_unit" > renamed.sigmal
sed 's/) Unary.Zero =$/) (Unary.Next Unary.Zero) =/' "$source_unit" > endpoint.sigmal
sed 's/Unary\.Zero/(Unary.Next Unary.Zero)/g' "$source_unit" > successor.sigmal
sed 's/Refl/Fixed/g' "$source_unit" > key.sigmal
sed 's/Refl : Same A x x;/Refl : Same A x y;/' "$source_unit" > family.sigmal
sed -e '/^identity = /s/A/Unary/g' -e '/^identity = /s/= x;/= Unary.Zero;/' "$source_unit" > shadow.sigmal

for control in ./*.sigmal; do
    if cmp -s "$source_unit" "$control"; then
        printf 'Mutation did not change %s\n' "$control" >&2
        exit 1
    fi
done
if ./read-identity < shadow.sigmal > shadow.term 2> shadow.error; then
    printf 'Resolved a constructor through a shadowing local\n' >&2
    exit 1
fi
grep -F 'no constructor Unary.Zero in this scope' shadow.error >/dev/null

cat > SourceRun.agda <<'AGDA'
{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}
module SourceRun where
open import FunctionTerms
open import FunctionBinders using (bind; result; signature; abstraction)
open import FunctionConversion using (U)
open import FunctionNormalization using (outcome; accepted; rejected; unfinished; module WithBudget)
open import Agda.Builtin.Maybe using (just)
open import ClosedIdentityReplay using (atEndpoints; module UnitReplay)
open UnitReplay
AGDA
emit() {
    printf '\n%s : Reading\n%s = ' "$1" "$1" >> SourceRun.agda
    ./read-identity < "$2" >> SourceRun.agda
}
emit original "$source_unit"
emit renamed renamed.sigmal
emit endpoint endpoint.sigmal
emit successor successor.sigmal
emit changedKey key.sigmal
emit changedFamily family.sigmal

cat >> SourceRun.agda <<'AGDA'
original-body : Reading.body original ≡ unit (claim idZ z)
original-body = refl

renamed-binders : renamed ≡ original
renamed-binders = refl

positive : replayReading 3 original refl ≡ just accepted
positive = refl

insufficient-fuel : replayReading 0 original refl ≡ just unfinished
insufficient-fuel = refl

bad-annotation : replayReading 3 endpoint refl ≡ just rejected
bad-annotation = refl

other-claim : replayReading 3 successor refl ≡ just rejected
other-claim = refl

one = App (var 2) (var 3)
valid-at-one : outcome (WithBudget.replay 3 families
  (atEndpoints (var 1) (var 4) one one) (Reading.body successor)) ≡ accepted
valid-at-one = refl

data Impossible : Set where

wrong-key : Reading.declarations changedKey ≡ expectedDeclarations → Impossible
wrong-key ()

wrong-result : Reading.declarations changedFamily ≡ expectedDeclarations → Impossible
wrong-result ()
AGDA
agda --no-libraries -Werror SourceRun.agda
