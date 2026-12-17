#!/bin/sh
set -eu

examples=$(CDPATH= cd -P "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/sigmal-identity.XXXXXXXX")
trap 'rm -rf "$work"' 0
trap 'exit 1' HUP INT TERM
case ${SIGMALC-} in
    /*) ;;
    */*) SIGMALC=$PWD/$SIGMALC ;;
esac
cp "$examples"/*.agda "$work/"
cd "$work"
rustc --edition=2021 -Dwarnings "$examples/read-identity.rs" -o read-identity
cc -std=c11 -O2 -Wall -Wextra -Werror -c "$examples/check-reader-location.c" -o reader-host.o
rustc --edition=2021 -Dwarnings --test --cfg c_reader_test -C link-arg=reader-host.o \
    "$examples/read-identity.rs" -o check-reader
./check-reader
source_unit=$examples/closed-identity.sigmal

# Comments may separate tokens. The independent core claim below stays fixed.
sed '/^::: /d' "$source_unit" > plain-proof.sigmal
./read-identity < "$source_unit" > with-doc.term
./read-identity < plain-proof.sigmal > plain.term
cmp with-doc.term plain.term

# Agda compares the reconstructed packages with the source readings below.
rustc --edition=2021 -Dwarnings --test "$examples/proof-package.rs" -o check-package
./check-package
rustc --edition=2021 -Dwarnings "$examples/proof-package.rs" -o proof-package
./proof-package --binary > identity.cbor
cmp identity.cbor "$examples/closed-identity.cbor"
./proof-package --agda > package.term
# A client package that imports the library by digest links to the same term.
for part in library client; do
    ./proof-package "--$part" --binary > "$part.cbor"
    cmp "$part.cbor" "$examples/identity-$part.cbor"
done
./proof-package --linked --binary > linked.cbor
cmp identity.cbor linked.cbor
./proof-package --linked --agda > linked.term
cmp package.term linked.term

# Compare the reader's verdicts with the Agda validators, then reverse one verdict.
./proof-package --literal-checks > PackageLiterals.agda
agda --no-libraries -Werror PackageLiterals.agda
sed -e 's/^module PackageLiterals/module FlippedLiterals/' -e '/B.check true /s/true$/false/' PackageLiterals.agda > FlippedLiterals.agda
if cmp -s PackageLiterals.agda FlippedLiterals.agda || agda --no-libraries -Werror FlippedLiterals.agda >/dev/null 2>&1; then
    printf 'A changed literal verdict still checked\n' >&2
    exit 1
fi
rm FlippedLiterals.agda

# Keep the consumer's claim fixed while changing the producer.
sed -e '/^identity = /s/A/Unary/g' -e '/^identity = /s/x/value/g' "$source_unit" > renamed.sigmal
sed 's/) Unary.Zero =$/) (Unary.Next Unary.Zero) =/' "$source_unit" > endpoint.sigmal
sed 's/Unary\.Zero/(Unary.Next Unary.Zero)/g' "$source_unit" > successor.sigmal
# A package that writes each endpoint as the numeral 1 reads as this successor unit.
./proof-package --one --agda > one.term
sed 's/Refl/Fixed/g' "$source_unit" > key.sigmal
sed 's/Refl : Same A x x;/Refl : Same A x y;/' "$source_unit" > family.sigmal
sed -e '/^identity = /s/A/Unary/g' -e '/^identity = /s/= x;/= Unary.Zero;/' "$source_unit" > shadow.sigmal

sed '/^Unary = /s/Next : Unary -> Unary; //' "$source_unit" > missing.sigmal
sed '/^Unary = /s/};/Other; };/' "$source_unit" > extra.sigmal
sed '/^Unary = /s/Zero; Next : Unary -> Unary;/Zero : Unary -> Unary; Next;/' "$source_unit" > signatures.sigmal

sed 's/^proof :/apply = \\ (f : Unary -> Unary) (x : Unary) -> Unary = f x; proof :/
s/identity Unary Unary.Zero/apply (identity Unary) Unary.Zero/' "$source_unit" > higher.sigmal
sed 's/^identity =/choose = \\ (_ : Unary) -> (Unary -> $ { 0 }) = Same Unary Unary.Zero; identity =/
s/Same\.Refl Unary Unary.Zero;/(choose Unary.Zero).Refl;/' "$source_unit" > choose-proof.sigmal
sed 's/^proof :/api = \&{ F = Same Unary Unary.Zero; }; proof :/
s/Same\.Refl Unary Unary.Zero;/api.F.Refl;/' "$source_unit" > projected-proof.sigmal
sed 's/^proof :/pick = \\ (x : Unary) (y : Unary) -> Unary = x; proof :/
s/identity Unary Unary.Zero/pick Unary.Zero (Unary.Next Unary.Zero)/' "$source_unit" > capture.sigmal
sed 's/^atZero = /atZero = (/; s/f Unary.Zero;$/f Unary.Zero);/
s/^n : .*/n : Unary = atZero (\\ (x : Unary) -> Unary = x);/' "$examples/lambda-proof.sigmal" > grouped.sigmal
sed 's/^n : .*/n : Unary = atZero \\ (x : Unary) -> Unary = Unary.Next x;/' "$examples/lambda-proof.sigmal" > shifted.sigmal
sed 's/^n : .*/n : Unary = (\\ (A : $ { 0 }) (x : A) -> A = x) Unary Unary.Zero;/' "$examples/lambda-proof.sigmal" > inline-direct.sigmal
sed 's/^n : .*/AsUnary = \\ (_ : $ { 0 }) -> $ { 0 } = Unary; n : AsUnary \\ (y : Unary) -> Unary = Unary.Zero;/' "$examples/lambda-proof.sigmal" > product.sigmal
sed 's/^proof :/u : $ { 2 } = $ { 1 }; proof :/' "$source_unit" > universe.sigmal
sed 's/u : $ { 2 }/u : $ { 3 }/' universe.sigmal > wrong-level.sigmal
sed 's/^proof :/bad : $ { 0 } = $ { 0 }; proof :/' "$source_unit" > unused.sigmal
sed 's/^proof :/bad = \\ (f : Unary -> Unary) -> Same Unary (f Unary.Zero) Unary.Zero = Same.Refl Unary Unary.Zero; proof :/' "$source_unit" > neutral.sigmal
sed 's/^proof :/T : $ { 0 } = Unary; id : T -> T = identity T; proof :/
s/identity Unary Unary.Zero/id Unary.Zero/' "$source_unit" > alias.sigmal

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

module Records where
  open import RecordSource using (module Prefix; Input; recordReading; check; checkWithUnit; _∷_; []; _≡_; refl)
  open import RecordReplay using (accepted; rejected; pending)
  open import FamilyConstructors using (ready; invalid; unfinished; unavailable)
  open import Agda.Builtin.Bool using (true)
  import RawTerms true as R
  import RawConversion true as C

  -- Indexed Unary Unary.Zero in the installed family context.
  atIndex : R.Term → R.Term
  atIndex n = R.App (R.App (R.var 1) (R.var 4)) n
  atZero = atIndex (R.var 3)

  -- In the smaller unit only Unary, Zero and Next precede the record.
  interface : R.Term → R.Term
  interface T = R.RCons R.on 0 (C.U 0) (R.RCons R.on 1
    (R.Pi T (R.ren R.suc T)) (R.RNil R.on))
  unary = R.var 2
  fixed = interface (R.var 3)
  linked = interface (R.var 0)
  dependentInput = R.RCons R.on 0 (C.U 0)
    (R.RCons R.on 1 (R.Pi (R.var 0) (R.var 4)) (R.RNil R.on))
  copied = R.RCons R.on 0 (C.U 0) (R.RCons R.on 1 (C.U 0)
    (R.RCons R.on 2 (R.Pi (R.var 4) (R.var 5)) (R.RNil R.on)))

  indexedAt : R.Term → R.Term
  indexedAt i = R.RCons R.on 0 (R.var 4)
    (R.RCons R.on 1 (R.App (R.App (R.var 2) (R.var 5)) i) (R.RNil R.on))
  fixedIndex = indexedAt (R.var 4)
  emptyType = R.RNil R.on
  unitType = R.App (R.var 1) (R.var 2)

  -- Adding Other, Mark and Extra shifts the first family back three slots.
  firstZero = R.ren (λ i → R.suc (R.suc (R.suc i))) atZero
  otherZero = R.App (R.App (R.var 2) (R.var 7)) (R.var 6)
  zero = R.var 3
  one = R.App (R.var 2) zero
  pairAt : R.Term → R.Term → R.Term
  pairAt a b = R.App (R.App (R.var 1) a) b
AGDA
factory=$examples/record-factory.sigmal
sed 's/F = Indexed Unary; make = Indexed\.Mark Unary;/make = Indexed.Mark Unary; F = Indexed Unary;/' "$factory" > reversed-fields.sigmal
sed 's/= p\.make x;/= Indexed.Mark A x;/' "$factory" > concrete-builder.sigmal
sed 's/ make = Indexed\.Mark Unary;//' "$factory" > missing-builder.sigmal
sed 's/p\.make x/p.unknown x/' "$factory" > missing-key.sigmal
sed 's/F = Indexed Unary;/F = \\ (_ : Unary) -> $ { 0 } = Unary;/
s/^build Unary api Unary\.Zero$/Indexed.Mark Unary Unary.Zero/' "$factory" > unused-builder.sigmal
grep -F -x 'Indexed.Mark Unary Unary.Zero' unused-builder.sigmal >/dev/null
sed 's/make = Indexed\.Mark Unary;/make = \\ (x : Unary) -> Unary = x;/' unused-builder.sigmal > constant.sigmal
sed '/^Factory = /,$d' "$factory" > sibling.sigmal
cat >> sibling.sigmal <<'SIGMAL'
Pair : $ { 0 } = &{ left : Unary; right : Unary; };
left : Unary = Unary.Next Unary.Zero;
pair : Pair = &{ left = Unary.Zero; right = left; };
keep = \ (p : Pair) -> Pair = p;
r : Pair = keep pair;
Indexed.Mark Unary r.right
SIGMAL
sed 's/left = Unary\.Zero; right = left;/right = left; left = Unary.Zero;/' sibling.sigmal > outer.sigmal
inference=$examples/record-inference.sigmal
sed 's/^r =/r : \&{ A : $ { 0 }; f : A -> A; } =/' "$inference" > explicit-row.sigmal
sed 's/^r$/alias = r; alias/' "$inference" > inferred-alias.sigmal
grep -F -x 'alias = r; alias' inferred-alias.sigmal >/dev/null
sed 's/A = Unary;/A = Unary; B = A;/; s/(x : A) -> A/(x : B) -> B/' "$inference" > copied-field.sigmal
grep -F '(x : B) -> B' copied-field.sigmal >/dev/null
sed 's/^api : Factory Unary =/api =/' "$factory" > inferred-factory.sigmal
sed 's/^build Unary api Unary\.Zero$/api.make Unary.Zero/' inferred-factory.sigmal > direct-maker.sigmal
sed 's/^r$/alias = r; alias.f Unary.Zero/' "$inference" > use-alias.sigmal
sed 's/alias\.f /alias.absent /' use-alias.sigmal > absent-alias.sigmal
sed 's/A = Unary;/A = Unary; bad = Unary.Zero Unary.Zero;/' "$inference" > invalid-field.sigmal
sed '/^Factory = /,$d' "$factory" > inferred-index.sigmal
printf '%s\n' '&{ i = Unary.Zero; x = Indexed.Mark Unary i; }' >> inferred-index.sigmal
nested=$examples/nested-factory.sigmal
sed '/^build = /,$d' "$factory" > nested-parameter.sigmal
cat >> nested-parameter.sigmal <<'SIGMAL'
Box : $ { 1 } = &{ inner : Factory Unary; };
box : Box = &{ inner = api; };
run = \ (b : Box) (x : Unary) -> b.inner.F x = b.inner.make x;
run box Unary.Zero
SIGMAL
sed 's/b\.inner\.make x/b.inner.F.Mark x/' nested-parameter.sigmal > opaque.sigmal
sed 's/box\.tools\.F z/box.absent.F z/' "$nested" > absent-path.sigmal

# The arguments to Pair come from different records. No annotation fixes v's type.
sed '/^Indexed = /,$d' "$nested" > two-arguments.sigmal
cat >> two-arguments.sigmal <<'SIGMAL'
Pair = \ (a : Unary) (b : Unary) -> $ { 0 } = #{ Here; };
first = &{ a = Unary.Zero; pad = Unary; P = Pair a; F = P; };
second = &{ inner = first; b = Unary.Next Unary.Zero; G = inner.F b; };
v = second.G.Here;
v
SIGMAL

# Both families export Mark. Keep F in the annotation when the body selects G.
sed '/^kit = /,$d' "$nested" > two-families.sigmal
cat >> two-families.sigmal <<'SIGMAL'
Other = \ (A : $ { 0 }) (x : A) -> $ { 0 } = #{
    Mark : \ (v : A) -> Other A v;
    Extra : \ (v : A) -> Other A v;
};
SIGMAL
sed '/^kit = /,$!d
s/F = Indexed A;/F = Indexed A; G = Other A;/' "$nested" >> two-families.sigmal
sed 's/F = Indexed A; G = Other A;/F = Other A; G = Indexed A;/' two-families.sigmal > exchanged.sigmal
sed 's/box\.tools\.F\.Mark/box.tools.G.Mark/; s/^v$/Indexed.Mark Unary Unary.Zero/' two-families.sigmal > wrong-mark.sigmal
grep -F -x 'v : box.tools.F z = box.tools.G.Mark z;' wrong-mark.sigmal >/dev/null
read_record() {
    if [ "$2" != "$factory" ] && cmp -s "$2" "$factory"; then
        printf 'Record mutation did not change %s\n' "$2" >&2
        exit 1
    fi
    printf '\n  %s : Input\n  %s = ' "$1" "$1" >> SourceRun.agda
    ./read-identity < "$2" >> SourceRun.agda
}
record_case() {
    read_record "$1" "$2"
    printf '  %s-result : check 8 %s %s ≡ ready %s\n  %s-result = refl\n' "$1" "$1" "${4:-atZero}" "$3" "$1" >> SourceRun.agda
}
printf '%s\n' 'R : (\ (T : $ { 1 }) -> $ { 1 } = T) ($ { 0 }) = &{}; R' > computed-empty.sigmal
printf '%s\n' '&{}' > empty-value.sigmal
printf '%s\n' 'r : &{} = &{}; r' > empty-annotation.sigmal
printf '%s\n' 'R : $ { 1 } = &{}; R' > high-empty.sigmal
printf '%s\n' 'r = &{}; r.absent' > empty-key.sigmal
printf '%s\n' 'r : &{} = &{ a = $ { 0 }; }; &{}' > extra-entry.sigmal
printf '%s\n' 'r : &{ a : $ { 1 }; } = &{}; &{}' > missing-entry.sigmal
printf '%s\n' 'R = &{}; r : R = &{}; r' > value-as-type.sigmal
printf '%s\n' 'r = &{}; {}' > after-empty.sigmal
printf '%s\n' 'r : &{} = {}; r' > unit-as-record.sigmal
record_case emptyAlias "$examples/empty-record.sigmal" accepted emptyType
record_case computedEmpty computed-empty.sigmal accepted '(C.U 0)'
record_case emptyValue empty-value.sigmal accepted emptyType
record_case emptyAnnotation empty-annotation.sigmal accepted emptyType
record_case highEmpty high-empty.sigmal rejected '(C.U 1)'
record_case emptyKey empty-key.sigmal rejected emptyType
read_record extraEntry extra-entry.sigmal
read_record missingEntry missing-entry.sigmal
read_record valueAsType value-as-type.sigmal
read_record afterEmpty after-empty.sigmal
read_record unitAsRecord unit-as-record.sigmal
inline=$examples/inline-factory.sigmal
sed 's/F = Indexed Unary; make = Indexed\.Mark Unary;/make = Indexed.Mark Unary; F = Indexed Unary;/' "$inline" > inline-reversed.sigmal
sed 's/ make = Indexed\.Mark Unary;//' "$inline" > inline-missing.sigmal
sed 's/Indexed\.Mark Unary;/Unary.Zero;/' "$inline" > inline-wrong.sigmal
sed '/^build Unary /,$d' "$inline" > inline-under.sigmal
cat >> inline-under.sigmal <<'SIGMAL'
at = \ (A : $ { 0 }) (x : A) -> Indexed A x =
    build A &{ F = Indexed A; make = Indexed.Mark A; } x;
at Unary Unary.Zero
SIGMAL
printf '%s\n' 'pass = \ (T : $ { 0 }) (x : T) -> T = x; pass &{} &{}' > inline-empty.sigmal
printf '%s\n' 'pass = \ (x : &{}) -> &{} = x; pass (pass &{})' > inline-nested.sigmal
cat > grouped-empty.sigmal <<'SIGMAL'
keep : ((&{}) -> &{}) = \ (x : (&{})) -> (&{}) = x;
keep (&{})
SIGMAL
sed '/^Indexed = /,$d' "$inline" > inline-ignore.sigmal
printf '%s\n' 'ignore = \ (r : &{}) -> Unary = Unary.Zero; ignore &{}' >> inline-ignore.sigmal
sed 's/ignore &{}$/ignore \&{ extra = Unary.Zero; }/' inline-ignore.sigmal > ignored-extra.sigmal
printf '%s\n' 'x = $ { 0 }; x &{}' > inline-nonfunction.sigmal
sed '/^Factory = /,$d' "$inline" > inline-field.sigmal
cat >> inline-field.sigmal <<'SIGMAL'
mark = \ (p : &{ x : Unary; }) -> Indexed Unary p.x = Indexed.Mark Unary p.x;
take = \ (r : &{ i : Unary; v : Indexed Unary i; }) -> Indexed Unary r.i = r.v;
take &{ i = Unary.Zero; v = mark &{ x = i; }; }
SIGMAL
sed 's/x = i;/x = Unary.Next i;/' inline-field.sigmal > wrong-inline-field.sigmal
sed 's/^build Unary /answer = build Unary /; s/ Unary\.Zero$/ Unary.Zero; answer/' "$inline" > inline-inferred.sigmal
cat > computed-domain.sigmal <<'SIGMAL'
R : $ { 0 } = &{};
Id = \ (T : $ { 0 }) -> $ { 0 } = T;
use = \ (g : Id (R -> R)) -> R = g &{};
use (\ (x : R) -> R = x)
SIGMAL
sed '/^Indexed = /,$d' "$inline" > inline-return.sigmal
cat >> inline-return.sigmal <<'SIGMAL'
R = &{ x : Unary; };
keep = \ (r : R) -> R = r;
(keep &{ x = Unary.Zero; }).x
SIGMAL
sed 's/^(keep \(.*\))\.x$/p = keep \1; p.x/' inline-return.sigmal > named-return.sigmal
grep -F -x 'p = keep &{ x = Unary.Zero; }; p.x' named-return.sigmal >/dev/null
sed 's/ignore &{}$/(ignore \&{}).x/' inline-ignore.sigmal > not-a-record.sigmal
record_case returnedProjection inline-return.sigmal accepted unary
record_case namedProjection named-return.sigmal accepted unary
record_case notARecord not-a-record.sigmal rejected unary
record_case computedDomain computed-domain.sigmal accepted emptyType
record_case inferredCall inline-inferred.sigmal accepted
record_case directFactory "$inline" accepted
record_case directReversed inline-reversed.sigmal accepted
record_case directMissing inline-missing.sigmal rejected
record_case directWrong inline-wrong.sigmal rejected
record_case directUnder inline-under.sigmal accepted
record_case directField inline-field.sigmal accepted
record_case wrongField wrong-inline-field.sigmal rejected
record_case directEmpty inline-empty.sigmal accepted emptyType
record_case directNested inline-nested.sigmal accepted emptyType
record_case groupedEmpty grouped-empty.sigmal accepted emptyType
record_case directIgnore inline-ignore.sigmal accepted unary
record_case ignoredExtra ignored-extra.sigmal rejected unary
read_record notCallable inline-nonfunction.sigmal
returned=$examples/return-factory.sigmal
sed '/^api = /,$d' "$returned" > return-unused.sigmal
printf '%s\n' 'Indexed.Mark Unary Unary.Zero' >> return-unused.sigmal
sed '/^    make = /d' return-unused.sigmal > return-missing.sigmal
sed 's/make = Indexed\.Mark A;/make = Unary.Zero;/' return-unused.sigmal > return-wrong.sigmal
sed '/^api = /,$d' "$returned" > return-direct.sigmal
printf '%s\n' '(factory Unary).make Unary.Zero' >> return-direct.sigmal
sed 's/\.make Unary\.Zero/.F.Mark Unary.Zero/' return-direct.sigmal > return-opaque.sigmal
sed 's/(A : $ { 0 }) -> Factory A =/(A : $ { 0 }) (_ : A) -> Factory A =/' return-direct.sigmal > return-partial.sigmal
sed 's/^api = factory Unary;/m = factory; api = m Unary;/' "$returned" > return-alias.sigmal
sed '/^factory = /,$d' "$returned" > return-higher.sigmal
cat >> return-higher.sigmal <<'SIGMAL'
use = \ (m : \ (A : $ { 0 }) -> Factory A) -> (m Unary).F Unary.Zero = (m Unary).make Unary.Zero;
use \ (A : $ { 0 }) -> Factory A = &{ make = Indexed.Mark A; F = Indexed A; }
SIGMAL
cat > return-unapplied.sigmal <<'SIGMAL'
R = &{ a : $ { 0 }; };
keep = \ (r : R) (s : R) -> R = r;
keep.a.K
SIGMAL
printf '%s\n' 'val = \ (x : &{}) -> &{} = &{}; val &{}' > return-value.sigmal
printf '%s\n' 'ty = \ (x : &{}) -> $ { 0 } = &{}; ty &{}' > return-type.sigmal
printf '%s\n' 'id = \ (T : $ { 1 }) -> $ { 1 } = T; ty = \ (x : &{}) -> id ($ { 0 }) = &{}; ty &{}' > return-computed.sigmal
record_case returnedFactory "$returned" accepted
record_case returnDirect return-direct.sigmal accepted
record_case returnAlias return-alias.sigmal accepted
record_case returnHigher return-higher.sigmal accepted
record_case returnPartial return-partial.sigmal rejected
record_case returnOpaque return-opaque.sigmal rejected
record_case returnUnused return-unused.sigmal accepted
record_case returnMissing return-missing.sigmal rejected
record_case returnWrong return-wrong.sigmal rejected
record_case returnUnapplied return-unapplied.sigmal rejected emptyType
record_case returnValue return-value.sigmal accepted emptyType
record_case returnType return-type.sigmal accepted '(C.U 0)'
record_case returnComputed return-computed.sigmal accepted '(C.U 0)'
initializer=$examples/nested-initializer.sigmal
sed 's/^box : .* = &{/box = \&{/' "$initializer" > infer-inner.sigmal
sed 's/f = .*/f = Unary.Zero; };/; s/^box\.inner$/Unary.Zero/' "$initializer" > bad-inner.sigmal
printf '%s\n' 'r = &{ inner = &{ x = &{}; }; y = inner.x; }; r.y' > inner-value.sigmal
printf '%s\n' 'r : &{ X : $ { 0 }; i : X; } = &{ X = &{}; i = (&{}); }; r.i' > inner-empty.sigmal
printf '%s\n' 'id = \ (T : $ { 1 }) -> $ { 1 } = T; r : id (&{ v : $ { 0 }; }) = &{ v = &{}; }; r.v' > inner-head.sigmal
printf '%s\n' 'r : &{ X : $ { 0 }; i : X; } = &{ i = &{}; X = &{}; }; r.i' > inner-later.sigmal
printf '%s\n' 'f = \ (x : &{}) -> $ { 0 } = &{}; r : &{ T : $ { 0 }; i : T; } = &{ i = &{}; T = f i; }; r.i' > inner-capture.sigmal
sed -n '1p' "$initializer" > inner-scope.sigmal
cat >> inner-scope.sigmal <<'SIGMAL'
r : &{ U : $ { 0 }; T : $ { 0 }; i : &{ x : T; }; p : Unary; } = &{
    U = Unary;
    i = &{ x = Unary.Zero; };
    p = Unary.Zero;
    T = U;
};
r.i.x
SIGMAL
printf '%s\n' 'r : &{ T : $ { 0 }; i : &{}; } = &{ i = &{}; T = &{}; }; r.i' > inner-independent.sigmal
sed -n '1p' "$initializer" > inner-binder.sigmal
cat >> inner-binder.sigmal <<'SIGMAL'
mk = \ (T : $ { 0 }) (y : T) -> &{ U : $ { 0 }; i : &{ x : T; }; } =
    &{ U = Unary; i = &{ x = y; }; };
(mk Unary Unary.Zero).i.x
SIGMAL
record_case innerBinder inner-binder.sigmal accepted unary
record_case independentInner inner-independent.sigmal accepted emptyType
record_case checkedInner "$initializer" accepted dependentInput
record_case inferredInner infer-inner.sigmal accepted fixed
record_case nestedValue inner-value.sigmal accepted emptyType
record_case nestedEmpty inner-empty.sigmal accepted emptyType
record_case nestedHead inner-head.sigmal accepted '(C.U 0)'
record_case nestedScope inner-scope.sigmal accepted unary
read_record badInner bad-inner.sigmal
forward=$examples/forward-initializer.sigmal
sed 's/T = &{};/T = $ { 0 };/' "$forward" > forward-wrong.sigmal
cat > forward-chain.sigmal <<'SIGMAL'
box : &{
    types : &{ Item : $ { 0 }; };
    pair : &{ item : types.Item; T : $ { 0 }; };
    copy : pair.T;
} = &{
    copy = &{};
    pair = &{ item = &{}; T = &{}; };
    types = &{ Item = &{}; };
};
box.copy
SIGMAL
cat > forward-sort.sigmal <<'SIGMAL'
box : &{ p : &{ K : $ { 1 }; }; X : p.K; } = &{ X = &{}; p = &{ K = $ { 0 }; }; }; box.X
SIGMAL
cat > forward-call.sigmal <<'SIGMAL'
R : $ { 0 } = &{};
box : &{ U : $ { 0 }; info : &{ T : $ { 0 }; }; x : info.T; } = &{
    U = R;
    x = &{};
    info = &{
        T = (\ (p : &{ member : U; K : $ { 0 }; }) -> $ { 0 } = p.K)
            &{ member = &{}; K = U; };
    };
};
box.x
SIGMAL
cat > forward-skip.sigmal <<'SIGMAL'
f = \ (x : &{}) -> $ { 0 } = &{};
r : &{ info : &{ T : $ { 0 }; }; u : &{}; x : info.T; } = &{
    x = &{};
    u = x;
    info = &{ T = f u; };
};
r.x
SIGMAL
record_case laterLiteral inner-later.sigmal accepted emptyType
record_case forwardPacket "$forward" accepted emptyType
record_case forwardSort forward-sort.sigmal accepted '(C.U 0)'
read_record forwardCall forward-call.sigmal
read_record forwardWrong forward-wrong.sigmal
read_record forwardSkip forward-skip.sigmal
read_record forwardChain forward-chain.sigmal
# A later call can supply a domain before its argument has a type.
cat > selector-type.sigmal <<'SIGMAL'
kind = \ (t : $ { 0 }) -> $ { 1 } = $ { 0 };
r : &{ T : $ { 1 }; i : T; } = &{ i = &{}; T = kind i; };
r.i
SIGMAL
sed 's/^r : [^=]*=/r =/' selector-type.sigmal > selector-inferred.sigmal
cat > selector-wrong.sigmal <<'SIGMAL'
f = \ (x : &{}) -> $ { 0 } = (&{} -> &{});
r : &{ T : $ { 0 }; i : T; } = &{ i = &{}; T = f i; };
&{}
SIGMAL
cat > selector-applied.sigmal <<'SIGMAL'
R : $ { 0 } = &{};
choose = \ (X : $ { 0 }) (x : X) -> $ { 0 } = X;
r : &{ U : $ { 0 }; T : $ { 0 }; i : T; j : T; } = &{
    U = R;
    i = &{};
    j = i;
    T = choose U i;
};
r.i
SIGMAL
cat > selector-linked.sigmal <<'SIGMAL'
id = \ (x : &{}) -> &{} = x;
f = \ (x : &{}) -> $ { 0 } = &{};
r : &{ T : $ { 0 }; i : T; j : T; } = &{
    i = &{};
    j = id i;
    T = f j;
};
r.i
SIGMAL
cat > selector-alias.sigmal <<'SIGMAL'
f = \ (x : &{}) -> $ { 0 } = &{};
r : &{ T : $ { 0 }; i : T; g : &{} -> $ { 0 }; } = &{
    i = &{};
    g = f;
    T = g i;
};
r.i
SIGMAL
cat > selector-conflict.sigmal <<'SIGMAL'
id = \ (x : &{}) -> &{} = x;
f = \ (t : $ { 0 }) -> $ { 1 } = $ { 0 };
r : &{ T : $ { 1 }; i : T; j : &{}; } = &{
    i = &{};
    j = id i; T = f i;
};
r.i
SIGMAL
sed 's/j = id i; T = f i;/T = f i; j = id i;/' selector-conflict.sigmal > selector-reversed.sigmal
cat > selector-opaque.sigmal <<'SIGMAL'
build = \ (sel : &{} -> $ { 0 }) -> &{ T : $ { 0 }; i : T; } =
    &{ i = &{}; T = sel i; };
&{}
SIGMAL
cat > selector-independent.sigmal <<'SIGMAL'
f = \ (x : &{}) -> $ { 0 } = &{};
r : &{ T : $ { 0 }; i : T; n : &{}; } = &{ i = &{}; n = &{}; T = f n; };
r.i
SIGMAL
record_case argumentValue inner-capture.sigmal accepted emptyType
record_case argumentType selector-type.sigmal accepted '(C.U 0)'
record_case argumentApplied selector-applied.sigmal accepted emptyType
record_case argumentLinked selector-linked.sigmal accepted emptyType
read_record argumentConflict selector-conflict.sigmal
read_record argumentReversed selector-reversed.sigmal
read_record argumentOpaque selector-opaque.sigmal
read_record argumentIndependent selector-independent.sigmal
record_case argumentHead selector-alias.sigmal accepted emptyType
read_record argumentInferred selector-inferred.sigmal
read_record argumentWrong selector-wrong.sigmal
# Search both sides of applications and the receiver of a projection.
nestedArg=$examples/nested-argument.sigmal
sed 's/(pass i) &{};/(pass i) \&{ extra = i; };/; s/^r\.i$/\&{}/' "$nestedArg" > extra-literal.sigmal
cat > earlier-argument.sigmal <<'SIGMAL'
f = \ (t : $ { 0 }) (x : t) (y : t) -> $ { 0 } = &{};
r : &{ U : $ { 0 }; T : $ { 0 }; i : T; } = &{ U = &{}; i = &{}; T = f U i i; };
r.i
SIGMAL
cat > both-arguments.sigmal <<'SIGMAL'
choose = \ (t : $ { 0 }) (u : $ { 0 }) -> $ { 1 } = $ { 0 };
r : &{ T : $ { 1 }; i : T; } = &{ i = &{}; T = choose i i; };
r.i
SIGMAL
cat > self-argument.sigmal <<'SIGMAL'
f = \ (A : $ { 0 }) (x : A) -> $ { 1 } = $ { 0 };
r : &{ T : $ { 1 }; i : T; } = &{ i = &{}; T = f i i; };
&{}
SIGMAL
cat > skip-function.sigmal <<'SIGMAL'
pass = \ (x : &{}) -> &{} = x;
f = \ (x : &{}) (y : &{}) -> $ { 0 } = &{};
r : &{ T : $ { 0 }; i : T; g : &{} -> &{}; } = &{
    i = &{};
    g = \ (x : &{}) -> &{} = i;
    T = f (g i) (pass i);
};
r.i
SIGMAL
cat > project-call.sigmal <<'SIGMAL'
pack = \ (x : &{}) -> &{ A : $ { 0 }; } = &{ A = &{}; };
r : &{ T : $ { 0 }; i : T; } = &{ i = &{}; T = (pack i).A; };
r.i
SIGMAL
cat > shadow-argument.sigmal <<'SIGMAL'
kind = \ (t : $ { 0 }) -> $ { 1 } = $ { 0 };
f = \ (g : $ { 0 } -> $ { 1 }) (x : &{}) -> $ { 0 } = &{};
r : &{ T : $ { 0 }; i : T; } = &{ i = &{}; T = f (\ (i : $ { 0 }) -> $ { 1 } = kind i) i; };
r.i
SIGMAL
cat > nested-lookup.sigmal <<'SIGMAL'
kind = \ (x : $ { 0 }) -> $ { 1 } = $ { 0 };
pass = \ (x : $ { 0 }) -> $ { 0 } = x;
r : &{ info : &{ T : $ { 1 }; i : T; }; x : info.T; } = &{
    x = &{};
    info = &{ i = &{}; T = kind (pass i); };
};
r.x
SIGMAL
cat > literal-before.sigmal <<'SIGMAL'
f = \ (t : $ { 0 }) (x : t) -> $ { 0 } = &{};
r : &{ T : $ { 0 }; i : T; } = &{ i = &{}; T = f &{} i; };
r.i
SIGMAL
cat > value-first.sigmal <<'SIGMAL'
kind = \ (v : &{}) (A : $ { 0 }) -> $ { 1 } = $ { 0 };
r : &{ T : $ { 1 }; i : T; n : T; } = &{ i = &{}; n = i; T = kind &{} n; };
r.i
SIGMAL
cat > shadow-before.sigmal <<'SIGMAL'
kind = \ (t : $ { 0 }) -> $ { 1 } = $ { 0 };
f = \ (t : $ { 1 }) (x : &{}) -> $ { 0 } = &{};
r : &{ T : $ { 0 }; i : T; } = &{ i = &{}; T = f ((\ (i : $ { 0 }) -> $ { 1 } = kind i) &{}) i; };
r.i
SIGMAL
cat > computed-blank.sigmal <<'SIGMAL'
Id = \ (A : $ { 1 }) -> $ { 1 } = A;
choose = \ (A : $ { 0 }) (u : $ { 0 }) (x : &{}) -> $ { 0 } = &{};
make = \ (f : Id ($ { 0 }) -> $ { 0 } -> &{} -> $ { 0 }) -> &{ T : $ { 0 }; i : T; U : $ { 0 }; Y : $ { 0 }; } =
    &{ i = &{}; U = &{}; Y = f &{} &{} i; T = U; };
(make choose).i
SIGMAL
sed 's/Y = f &{} &{} i/Y = f \&{} U i/' computed-blank.sigmal > named-blank.sigmal
sed 's/U = &{};/U = (\\ (A : $ { 0 }) -> $ { 0 } = A) \&{};/' named-blank.sigmal > skipped-blank.sigmal
sed 's/t : \$ { 0 }/t : $ { 1 }/' literal-before.sigmal > high-blank.sigmal
cat > projected-blank.sigmal <<'SIGMAL'
pick = \ (A : $ { 0 }) -> &{ use : A -> $ { 0 }; } =
    &{ use = \ (x : A) -> $ { 0 } = A; };
r : &{ T : $ { 0 }; i : T; } = &{ i = &{}; T = (pick &{}).use i; };
r.i
SIGMAL
cat > bad-empty-argument.sigmal <<'SIGMAL'
bad = \ (f : &{} -> &{}) (x : &{}) -> $ { 0 } = &{};
r : &{ T : $ { 0 }; i : T; } = &{ i = &{}; T = bad &{} i; };
&{}
SIGMAL
cat > nonempty-before.sigmal <<'SIGMAL'
pass = \ (r : &{ A : $ { 0 }; }) (x : r.A) -> $ { 0 } = r.A;
r : &{ T : $ { 0 }; i : T; } = &{ i = &{}; T = pass &{ A = &{}; } i; };
r.i
SIGMAL
cat > skip-before.sigmal <<'SIGMAL'
pass = \ (x : &{}) -> &{} = x;
f = \ (x : &{}) (y : &{}) -> $ { 0 } = &{};
r : &{ T : $ { 0 }; i : T; g : &{} -> &{} -> &{}; } = &{
    i = &{};
    g = \ (v : &{}) (x : &{}) -> &{} = x;
    T = f (g &{} i) (pass i);
};
r.i
SIGMAL
cat > bad-function.sigmal <<'SIGMAL'
T : $ { 0 } = &{};
r : &{ T : $ { 0 }; i : T; } = &{ i = &{}; T = T i &{}; };
&{}
SIGMAL
sed 's/T i &{}/T \&{} i/' bad-function.sigmal > bad-before.sigmal
cat > computed-first.sigmal <<'SIGMAL'
Id = \ (T : $ { 0 }) -> $ { 0 } = T;
f = \ (x : &{}) (y : &{}) -> $ { 0 } = &{};
id = \ (x : &{}) -> &{} = x;
make = \ (g : Id (&{} -> &{})) -> &{ T : $ { 0 }; i : T; } =
    &{ i = &{}; T = f (g i) (id i); };
(make id).i
SIGMAL
sed 's/i : T; }/i : T; h : \&{} -> \&{}; }/; s/T = f (g i)/h = g; T = f (h i)/' computed-first.sigmal > aliased-first.sigmal
record_case nestedArgument "$nestedArg" accepted emptyType
record_case earlierArgument earlier-argument.sigmal accepted emptyType
record_case bothArguments both-arguments.sigmal accepted '(C.U 0)'
record_case skipFunction skip-function.sigmal accepted emptyType
record_case projectCall project-call.sigmal accepted emptyType
record_case shadowArgument shadow-argument.sigmal accepted emptyType
read_record nestedLookup nested-lookup.sigmal
record_case literalBefore literal-before.sigmal accepted emptyType
record_case chooseTwice "$examples/empty-arguments.sigmal" accepted emptyType
record_case valueFirst value-first.sigmal accepted '(C.U 0)'
record_case shadowBefore shadow-before.sigmal accepted emptyType
record_case skipBefore skip-before.sigmal accepted emptyType
record_case projectedBlank projected-blank.sigmal accepted emptyType
read_record computedBlank computed-blank.sigmal
read_record namedBlank named-blank.sigmal
read_record skippedBlank skipped-blank.sigmal
read_record highBlank high-blank.sigmal
read_record badEmpty bad-empty-argument.sigmal
read_record badBefore bad-before.sigmal
read_record nonemptyBefore nonempty-before.sigmal
read_record badFunction bad-function.sigmal
read_record computedFirst computed-first.sigmal
read_record aliasBudget aliased-first.sigmal
read_record selfArgument self-argument.sigmal
read_record extraLiteral extra-literal.sigmal
# A bare reference carries the original field's type through local bindings.
alias=$examples/field-alias.sigmal
sed 's/^api : [^=]*=/api =/' "$alias" > no-expected.sigmal
cat > through-copy.sigmal <<'SIGMAL'
f = \ (x : &{}) -> $ { 0 } = &{};
pass = \ (x : &{}) -> &{} = x;
r : &{ T : $ { 0 }; i : T; n : T; U : $ { 0 }; y : T; } = &{
    i = &{};
    n = i;
    U = &{};
    y = n;
    T = f (pass y);
};
r.i
SIGMAL
cat > alias-gap.sigmal <<'SIGMAL'
f = \ (x : &{}) (y : &{}) -> $ { 0 } = &{};
r : &{ T : $ { 0 }; i : T; n : T; U : $ { 0 }; } = &{
    i = &{};
    n = i;
    U = &{};
    T = f n i;
};
r.i
SIGMAL
cat > explicit-alias.sigmal <<'SIGMAL'
pass = \ (x : &{}) -> &{} = x;
f = \ (x : &{}) -> $ { 0 } = &{};
r : &{ T : $ { 0 }; i : T; n : T; j : &{}; } = &{ i = &{}; n = i; j = pass n; T = f i; };
r.i
SIGMAL
cat > bad-operator.sigmal <<'SIGMAL'
c : $ { 0 } = &{};
r : &{ T : $ { 0 }; i : T; n : T; } = &{ i = &{}; n = i; T = c n; };
&{}
SIGMAL
cat > clash.sigmal <<'SIGMAL'
id = \ (x : &{}) -> &{} = x;
kind = \ (A : $ { 0 }) -> $ { 1 } = $ { 0 };
r : &{ T : $ { 1 }; i : T; n : T; j : &{}; } = &{ i = &{}; n = i; j = id n; T = kind i; };
&{}
SIGMAL
cat > alias-conflict.sigmal <<'SIGMAL'
f = \ (x : &{}) -> $ { 0 } = &{};
r : &{ T : $ { 0 }; i : T; n : $ { 0 }; } = &{
    i = &{};
    n = i;
    T = f n;
};
&{}
SIGMAL
cat > unrelated.sigmal <<'SIGMAL'
f = \ (x : &{}) -> $ { 0 } = &{};
v : &{} = &{};
r : &{ T : $ { 0 }; i : T; n : T; } = &{ i = &{}; n = v; T = f n; };
r.i
SIGMAL
cat > alias-projection.sigmal <<'SIGMAL'
f = \ (x : &{}) -> $ { 0 } = &{ value : &{}; };
r : &{ T : $ { 0 }; i : T; n : &{}; } = &{ i = &{ value = &{}; }; n = i.value; T = f n; };
r.n
SIGMAL
named=$examples/named-argument.sigmal
sed 's/U : \$ { 0 }/U : \&{}/; s/^r\.i$/\&{}/' "$named" > wrong-named.sigmal
cat > copied-arguments.sigmal <<'SIGMAL'
f = \ (u : &{}) (x : $ { 0 }) -> $ { 1 } = $ { 0 };
r : &{ T : $ { 1 }; i : T; u : &{}; v : &{}; n : T; } = &{
    i = &{};
    u = &{};
    v = u;
    n = i;
    T = f v n;
};
r.i
SIGMAL
cat > under-binder.sigmal <<'SIGMAL'
f = \ (g : $ { 0 } -> $ { 0 }) (x : &{}) -> $ { 0 } = &{};
r : &{ T : $ { 0 }; i : T; U : $ { 0 }; } = &{
    i = &{};
    U = &{};
    T = f (\ (x : $ { 0 }) -> $ { 0 } = U) i;
};
r.i
SIGMAL
record_case interfaceAlias "$alias" accepted '(C.U 0)'
record_case throughCopy through-copy.sigmal accepted emptyType
record_case aliasGap alias-gap.sigmal accepted emptyType
record_case explicitAlias explicit-alias.sigmal accepted emptyType
read_record noExpected no-expected.sigmal
read_record badOperator bad-operator.sigmal
read_record clash clash.sigmal
read_record aliasConflict alias-conflict.sigmal
record_case unrelated unrelated.sigmal accepted emptyType
read_record aliasProjection alias-projection.sigmal
record_case namedHead "$named" accepted emptyType
record_case copiedArguments copied-arguments.sigmal accepted '(C.U 0)'
read_record wrongNamed wrong-named.sigmal
read_record underBinder under-binder.sigmal
# The same two dependencies give six orders with U before V and i before n.
crossed=$examples/crossing-argument.sigmal
for order in 'U i V n' 'U i n V' 'U V i n' 'i U V n' 'i U n V' 'i n U V'; do
    label=order
    {
        sed '/^    U = /,$d' "$crossed"
        for key in $order; do
            label=$label$key
            grep "^    $key = " "$crossed"
        done
        sed -n '/^    T = /,$p' "$crossed"
    } > order.sigmal
    record_case "$label" order.sigmal accepted emptyType
done
{ printf '%s\n' 'U : &{} = &{};'; cat "$crossed"; } > shadowed-alias.sigmal
sed 's/T = f V n;/T = (\\ (A : $ { 0 }) -> $ { 0 } = A) V;/' "$crossed" > applied-alias.sigmal
sed 's/T = f V n;/T = V;/' "$crossed" > direct-alias.sigmal
sed 's/V : \$ { 0 };/V : $ { 0 }; W : $ { 0 };/; s/V = U;/V = U; W = V;/; s/f V n/f W n/' "$crossed" > chain-argument.sigmal
sed 's/U : \$ { 0 };/U : \&{};/; s/^r\.i$/\&{}/' "$crossed" > wrong-source.sigmal
sed 's/V = U;/V = (\\ (A : $ { 0 }) -> $ { 0 } = A) U;/' "$crossed" > computed-alias.sigmal
sed 's/V : \$ { 0 };/V : \&{};/; s/^r\.i$/\&{}/' "$crossed" > wrong-alias-field.sigmal
cat > alias-annotation.sigmal <<'SIGMAL'
r : &{ T : $ { 1 }; i : T; V : $ { 1 }; U : $ { 1 }; } = &{
    U = &{ a : $ { 0 }; };
    i = &{ a = &{}; };
    V = U;
    T = V;
};
r.i.a
SIGMAL
cat > captured-head.sigmal <<'SIGMAL'
f = \ (x : &{}) -> $ { 0 } = &{};
r : &{ T : $ { 0 }; i : T; g : &{} -> $ { 0 }; } = &{
    i = &{};
    g = \ (x : &{}) -> $ { 0 } = f i;
    T = g i;
};
r.i
SIGMAL
cat > alias-binder.sigmal <<'SIGMAL'
R = &{ X : $ { 0 }; };
f = \ (g : $ { 1 } -> $ { 0 }) (x : g R) -> $ { 0 } = &{};
r : &{ T : $ { 0 }; i : T; V : $ { 0 }; U : $ { 0 }; } = &{
    V = &{}; i = &{}; U = V;
    T = f (\ (x : $ { 1 }) -> $ { 0 } = U) i;
};
r.i
SIGMAL
cat > outer-alias.sigmal <<'SIGMAL'
f = \ (A : $ { 0 }) (x : A) -> $ { 0 } = A;
r : &{ info : &{ T : $ { 0 }; i : T; V : $ { 0 }; }; x : info.T; U : $ { 0 }; } = &{
    U = &{}; x = &{};
    info = &{ i = &{}; V = U; T = f V i; };
};
r.x
SIGMAL
sed 's/V = U;/V = x;/' outer-alias.sigmal > missing-outer.sigmal
cat > alias-receiver.sigmal <<'SIGMAL'
f = \ (A : $ { 0 }) (x : A) -> $ { 0 } = A;
r : &{ T : $ { 0 }; i : T; n : T; U : &{ A : $ { 0 }; }; V : &{ A : $ { 0 }; }; } = &{
    U = &{ A = &{}; }; i = &{}; V = U; n = i;
    T = f V.A n;
};
r.i
SIGMAL
sed 's/V : &{ A : \$ { 0 }; };/V : $ { 0 };/; s/V = U;/V = U.A;/; s/f V.A n/f V n/' alias-receiver.sigmal > projected-alias.sigmal
record_case directAlias direct-alias.sigmal accepted emptyType
read_record appliedAlias applied-alias.sigmal
read_record shadowedAlias shadowed-alias.sigmal
read_record chainArgument chain-argument.sigmal
read_record wrongSource wrong-source.sigmal
read_record badDefinition wrong-alias-field.sigmal
read_record rawAnnotated alias-annotation.sigmal
read_record computedAlias computed-alias.sigmal
read_record capturedHead captured-head.sigmal
read_record aliasBinder alias-binder.sigmal
read_record outerAlias outer-alias.sigmal
read_record missingOuter missing-outer.sigmal
read_record aliasReceiver alias-receiver.sigmal
read_record projectedAlias projected-alias.sigmal
# The inferred type of r.i must expose a record before the second lookup.
projected=$examples/selector-projection.sigmal
sed 's/^r\.i\.X$/r.i.other/' "$projected" > selector-absent.sigmal
cat > selector-tail.sigmal <<'SIGMAL'
f = \ (x : &{ X : $ { 0 }; copy : X; x : X; }) -> $ { 1 } = &{ X : $ { 0 }; copy : X; x : X; };
r : &{ T : $ { 1 }; i : T; } = &{ i = &{ X = &{}; x = &{}; copy = x; }; T = f i; };
r.i.x
SIGMAL
cat > selector-swap.sigmal <<'SIGMAL'
f = \ (x : &{ Y : $ { 0 }; X : $ { 0 }; }) -> $ { 1 } = &{ X : $ { 0 }; Y : $ { 0 }; };
r : &{ T : $ { 1 }; i : T; } = &{ i = &{ X = &{}; Y = &{}; }; T = f i; };
r.i.X
SIGMAL
read_record computedRow "$projected"
read_record absentKey selector-absent.sigmal
read_record throughTail selector-tail.sigmal
record_case swappedRow selector-swap.sigmal accepted '(C.U 0)'
record_case nested "$nested" accepted
read_record twoArguments two-arguments.sigmal
record_case nestedParameter nested-parameter.sigmal accepted
record_case opaqueFamily opaque.sigmal rejected
record_case missingPath absent-path.sigmal rejected
record_case twoFamilies two-families.sigmal accepted firstZero
record_case exchanged exchanged.sigmal accepted otherZero
record_case wrongMark wrong-mark.sigmal rejected firstZero
record_case factory "$factory" accepted
record_case reversed reversed-fields.sigmal accepted
record_case concrete concrete-builder.sigmal rejected
record_case missing missing-builder.sigmal rejected
record_case absent missing-key.sigmal rejected
record_case constant constant.sigmal accepted
record_case unused unused-builder.sigmal rejected
record_case sibling sibling.sigmal accepted
record_case outerName outer.sigmal rejected
record_case inferred "$inference" accepted fixed
record_case viaAlias inferred-alias.sigmal accepted fixed
record_case annotated explicit-row.sigmal accepted linked
record_case transitive copied-field.sigmal accepted copied
record_case directMaker direct-maker.sigmal accepted
record_case lostDependency inferred-factory.sigmal rejected
record_case useAlias use-alias.sigmal accepted unary
record_case absentAlias absent-alias.sigmal rejected unary
record_case finalLiteral inferred-index.sigmal accepted fixedIndex
read_record badField invalid-field.sigmal
cat >> SourceRun.agda <<'AGDA'

  no-keys : Input.keys emptyAlias ≡ []
  no-keys = refl

  keep-inner-input : check 8 checkedInner fixed ≡ ready rejected
  keep-inner-input = refl

  concrete-inner-input : check 8 inferredInner dependentInput ≡ ready rejected
  concrete-inner-input = refl

  unused-inner : check 8 badInner unary ≡ invalid
  unused-inner = refl

  unknown-outer-row : check 0 nestedHead (C.U 0) ≡ unfinished
  unknown-outer-row = refl

  import RawTyping true as Typing
  emptyRecordValue = R.Rec R.on [] emptyType R.end
  pairType = R.RCons R.on 0 (C.U 0) (R.RCons R.on 1 (R.var 0) emptyType)
  written = R.Rec R.on (1 ∷ 0 ∷ []) pairType (R.var 1 R.▹ R.var 0 R.▹ R.end)
  written-order : Input.body laterLiteral 8 Typing.nil ≡
    ready (R.Let pairType (R.Let emptyType emptyRecordValue (R.Let (C.U 0) emptyType written))
           (R.Get R.on 1 (R.var 0)))
  written-order = refl

  forward-wrong-result : check 8 forwardPacket (C.U 0) ≡ ready rejected
  forward-wrong-result = refl

  forward-bad-type : check 8 forwardWrong emptyType ≡ invalid
  forward-bad-type = refl

  forward-budget : check 1 forwardPacket emptyType ≡ unfinished
  forward-budget = refl

  forward-call : check 20 forwardCall emptyType ≡ ready accepted
  forward-call = refl

  forward-chain-small : check 8 forwardChain emptyType ≡ ready pending
  forward-chain-small = refl

  forward-chain : check 16 forwardChain emptyType ≡ ready accepted
  forward-chain = refl

  later-uses-intervening : check 8 forwardSkip emptyType ≡ unavailable
  later-uses-intervening = refl

  no-later-domain-without-row : check 8 argumentInferred (C.U 0) ≡ invalid
  no-later-domain-without-row = refl

  incompatible-domains : check 8 argumentConflict emptyType ≡ invalid
  incompatible-domains = refl

  incompatible-reversed : check 8 argumentReversed emptyType ≡ invalid
  incompatible-reversed = refl

  opaque-result : check 8 argumentOpaque emptyType ≡ invalid
  opaque-result = refl

  different-argument : check 8 argumentIndependent emptyType ≡ unavailable
  different-argument = refl

  domain-alone-insufficient : check 8 argumentWrong emptyType ≡ invalid
  domain-alone-insufficient = refl

  skipped-outer-field : check 10 nestedLookup (C.U 0) ≡ ready accepted
  skipped-outer-field = refl

  sort-test-needs-reduction : check 0 computedBlank emptyType ≡ unfinished
  sort-test-needs-reduction = refl

  sort-test-complete : check 10 computedBlank emptyType ≡ ready accepted
  sort-test-complete = refl

  named-needs-reduction : check 0 namedBlank emptyType ≡ unfinished
  named-needs-reduction = refl

  named-reduced : check 10 namedBlank emptyType ≡ ready accepted
  named-reduced = refl

  skipped-before-reduction : check 0 skippedBlank emptyType ≡ unavailable
  skipped-before-reduction = refl

  still-skipped : check 10 skippedBlank emptyType ≡ unavailable
  still-skipped = refl

  no-implicit-lift : check 8 highBlank emptyType ≡ invalid
  no-implicit-lift = refl

  empty-at-function : check 8 badEmpty emptyType ≡ invalid
  empty-at-function = refl

  nonfunction-before-field : check 8 badBefore emptyType ≡ invalid
  nonfunction-before-field = refl

  nonempty-before-field : check 8 nonemptyBefore emptyType ≡ unavailable
  nonempty-before-field = refl

  not-a-function : check 8 badFunction emptyType ≡ invalid
  not-a-function = refl

  first-needs-reduction : check 0 computedFirst emptyType ≡ unfinished
  first-needs-reduction = refl

  first-reduced : check 10 computedFirst emptyType ≡ ready accepted
  first-reduced = refl

  incompatible-repeat : check 8 selfArgument emptyType ≡ invalid
  incompatible-repeat = refl

  discarded-argument : check 8 extraLiteral emptyType ≡ invalid
  discarded-argument = refl

  no-expected : check 8 noExpected (C.U 0) ≡ invalid
  no-expected = refl

  bad-operator : check 8 badOperator emptyType ≡ invalid
  bad-operator = refl

  alias-before-direct : check 8 clash emptyType ≡ invalid
  alias-before-direct = refl

  wrong-alias-type : check 8 aliasConflict emptyType ≡ invalid
  wrong-alias-type = refl

  alias-projection : check 8 aliasProjection emptyType ≡ unavailable
  alias-projection = refl

  declared-as-value : check 8 wrongNamed emptyType ≡ invalid
  declared-as-value = refl

  keep-binder-scope : check 8 underBinder emptyType ≡ unavailable
  keep-binder-scope = refl

  first-alias-needs-reduction : check 0 aliasBudget emptyType ≡ unfinished
  first-alias-needs-reduction = refl

  first-alias-reduced : check 16 aliasBudget emptyType ≡ ready accepted
  first-alias-reduced = refl

  recheck-alias : check 12 badDefinition emptyType ≡ invalid
  recheck-alias = refl

  read-alias-record : check 14 rawAnnotated (C.U 0) ≡ ready accepted
  read-alias-record = refl

  -- Inside i, the annotation refers past a to U. The lets still bind U, i, V, T.
  aliasRow = R.RCons R.on 0 (C.U 1) (R.RCons R.on 1 (R.var 0)
               (R.RCons R.on 2 (C.U 1) (R.RCons R.on 3 (C.U 1) emptyType)))
  fieldRow = R.RCons R.on 4 (C.U 0) emptyType
  fieldValue = R.Let (C.U 0) emptyType (R.Rec R.on (4 ∷ []) (R.var 1) (R.var 0 R.▹ R.end))
  aliasValue = R.Rec R.on (3 ∷ 1 ∷ 2 ∷ 0 ∷ []) aliasRow
                 (R.var 3 R.▹ R.var 2 R.▹ R.var 1 R.▹ R.var 0 R.▹ R.end)
  alias-annotation : Input.body rawAnnotated 14 Typing.nil ≡
    ready (R.Let aliasRow
      (R.Let (C.U 1) fieldRow (R.Let (R.var 0) fieldValue
        (R.Let (C.U 1) (R.var 1) (R.Let (C.U 1) (R.var 0) aliasValue))))
      (R.Get R.on 4 (R.Get R.on 1 (R.var 0))))
  alias-annotation = refl

  earlier-binding : check 12 shadowedAlias emptyType ≡ ready accepted
  earlier-binding = refl

  apply-to-alias : check 12 appliedAlias emptyType ≡ ready accepted
  apply-to-alias = refl

  longer-chain : check 12 chainArgument emptyType ≡ ready accepted
  longer-chain = refl

  recheck-original : check 12 wrongSource emptyType ≡ invalid
  recheck-original = refl

  captured-argument : check 12 capturedHead emptyType ≡ unavailable
  captured-argument = refl

  alias-under-binder : check 12 aliasBinder emptyType ≡ ready accepted
  alias-under-binder = refl

  earlier-outer-slot : check 12 outerAlias emptyType ≡ ready accepted
  earlier-outer-slot = refl

  skipped-outer-slot : check 12 missingOuter emptyType ≡ unavailable
  skipped-outer-slot = refl

  project-after-alias : check 12 aliasReceiver emptyType ≡ ready accepted
  project-after-alias = refl

  projection-is-not-an-alias : check 12 projectedAlias emptyType ≡ unavailable
  projection-is-not-an-alias = refl

  application-is-not-an-alias : check 12 computedAlias emptyType ≡ unavailable
  application-is-not-an-alias = refl

  -- The same reduction budget applies before both successful and failed lookups.
  before-row : check 4 computedRow (C.U 0) ≡ ready pending
  before-row = refl

  before-absence : check 4 absentKey (C.U 0) ≡ ready pending
  before-absence = refl

  field-type : check 5 computedRow (C.U 0) ≡ ready accepted
  field-type = refl

  wrong-field-type : check 5 computedRow emptyType ≡ ready rejected
  wrong-field-type = refl

  missing-after-reduction : check 5 absentKey (C.U 0) ≡ ready rejected
  missing-after-reduction = refl

  dependent-tail : check 16 throughTail emptyType ≡ ready accepted
  dependent-tail = refl

  wrong-return-index : check 8 returnedFactory (atIndex one) ≡ ready rejected
  wrong-return-index = refl

  unknown-result : check 0 returnComputed (C.U 0) ≡ unfinished
  unknown-result = refl

  non-function : check 8 notCallable (C.U 0) ≡ invalid
  non-function = refl

  empty-result : check 8 directEmpty (C.U 0) ≡ ready rejected
  empty-result = refl

  unknown-function-type : check 0 computedDomain emptyType ≡ unfinished
  unknown-function-type = refl

  unknown-head : check 0 computedEmpty (C.U 0) ≡ unfinished
  unknown-head = refl

  value-by-default : check 8 emptyValue (C.U 0) ≡ ready rejected
  value-by-default = refl

  invalid-annotation : check 8 valueAsType emptyType ≡ invalid
  invalid-annotation = refl

  -- Building the final literal checks the preceding context, including unused r.
  extra-entry : check 8 extraEntry emptyType ≡ invalid
  extra-entry = refl

  missing-entry : check 8 missingEntry emptyType ≡ invalid
  missing-entry = refl

  unit-after-record : checkWithUnit 8 afterEmpty unitType ≡ ready accepted
  unit-after-record = refl

  unit-as-record : checkWithUnit 8 unitAsRecord emptyType ≡ ready rejected
  unit-as-record = refl

  record-as-unit : checkWithUnit 8 emptyValue unitType ≡ ready rejected
  record-as-unit = refl

  bad-initializer : check 8 badField fixed ≡ invalid
  bad-initializer = refl

  no-invented-index : check 8 finalLiteral (indexedAt (R.var 0)) ≡ ready rejected
  no-invented-index = refl

  no-invented-dependency : check 8 inferred linked ≡ ready rejected
  no-invented-dependency = refl

  no-erased-dependency : check 8 annotated fixed ≡ ready rejected
  no-erased-dependency = refl

  labels : Input.keys factory ≡ "F" ∷ "make" ∷ []
  labels = refl

  nested-keys : Input.keys nested ≡ "A" ∷ "F" ∷ "tools" ∷ []
  nested-keys = refl

  exchanged-family : check 8 exchanged firstZero ≡ ready rejected
  exchanged-family = refl

  separate-records : check 20 twoArguments (pairAt zero one) ≡ ready accepted
  separate-records = refl

  reversed-arguments : check 20 twoArguments (pairAt one zero) ≡ ready rejected
  reversed-arguments = refl

  distinct : Input.keys absent ≡ "F" ∷ "make" ∷ "unknown" ∷ []
  distinct = refl

  pair-keys : Input.keys sibling ≡ "left" ∷ "right" ∷ []
  pair-keys = refl

  no-steps : check 0 factory atZero ≡ ready pending
  no-steps = refl

  atOne = atIndex one
  wrong-index : check 8 factory atOne ≡ ready rejected
  wrong-index = refl

  before-shadowing : check 8 outerName atOne ≡ ready accepted
  before-shadowing = refl

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.String using (String; primStringEquality)
open import FunctionTerms
open import FunctionTyping using (nil; param)
open import FamilyConstructors using (Result; ready; invalid; unavailable)
import FamilyComparison as FC
open import FunctionBinders using (bind; result; signature; abstraction)
open import FunctionConversion using (U)
open import FunctionNormalization using (accepted; rejected; unfinished)
open import Agda.Builtin.Maybe using (just)
open import ClosedIdentityReplay using (atEndpoints; module UnitReplay)
open UnitReplay
import PackageLambdas as Packages
module Wire = Packages.Forms
data Impossible : Set where

open Tables using (installed)
AGDA
check_table() {
    emit "$1" "$2"
    printf '  %s-table : Tables.derive %s nil (Reading.declarations %s) ≡ ' "$1" "${3:-0}" "$1" >> SourceRun.agda
    ./read-identity --derive < "$2" >> SourceRun.agda
    printf '  %s-table = refl\n' "$1" >> SourceRun.agda
}
case_source() {
    if [ "$order" = zeroFirst ]; then
        cat "$1"
    else
        # Exchange the first two entries, carrying each signature with its key.
        sed '/^Unary = /s/#{ \([^;{}]*;\) \([^;{}]*;\)/#{ \2 \1/' "$1"
    fi
}
emit() {
    printf '\n  %s : Reading\n  %s = ' "$1" "$1" >> SourceRun.agda
    ./read-identity < "$2" > reading.term
    cat reading.term >> SourceRun.agda
}
# Each completed Rust check returns a reading and its type, or a reason for rejection.
check_proof() {
    if ./read-identity "--check-$2" < case.sigmal > pair 2> failure; then
        [ "$3" = accepted ]
        [ "$(wc -l < pair)" -eq 2 ]
        sed -n '1p' pair > checked.term
        cmp reading.term checked.term
        expected='zeroRef order'
        if [ "$2" = one ]; then expected='App (nextRef order) (zeroRef order)'; fi
        cat >> SourceRun.agda <<AGDA
  $1-$2-type : $(sed -n '2p' pair) ≡ claimAt ($expected)
  $1-$2-type = refl
AGDA
    else
        [ "$?" -eq 1 ]
        [ "$3" != accepted ]
        [ ! -s pair ]
        if ! grep -Fx "$3" failure >/dev/null; then
            printf 'Unexpected result for %s at %s, expected %s\n' "$1" "$2" "$3" >&2
            cat failure >&2
            exit 1
        fi
    fi
}
emit_identity() {
    case_source "$2" > case.sigmal
    check_table "$1" case.sigmal
    check_proof "$1" zero "$3"
    case "$3" in
        Declarations) return ;;
        accepted) verdict=accepted ;;
        IllTyped|WrongClaim) verdict=rejected ;;
        *) exit 1 ;;
    esac
    cat >> SourceRun.agda <<AGDA
  $1-at-zero : replayReading order ${4-3} $1 refl ≡ just $verdict
  $1-at-zero = refl
AGDA
}
for order in zeroFirst nextFirst; do
    printf '\nmodule Cases-%s where\n  order = %s\n' "$order" "$order" >> SourceRun.agda
    emit_identity original "$source_unit" accepted
    emit_identity renamed renamed.sigmal accepted
    emit_identity endpoint endpoint.sigmal IllTyped
    emit_identity successor successor.sigmal WrongClaim
    check_proof successor one accepted
    emit_identity higher higher.sigmal accepted 8
    emit_identity selectedProof choose-proof.sigmal accepted 8
    emit_identity projectedProof projected-proof.sigmal accepted 8
    emit_identity capture capture.sigmal accepted 8
    emit_identity bareLambda "$examples/lambda-proof.sigmal" accepted 8
    emit_identity groupedLambda grouped.sigmal accepted 8
    emit_identity shiftedLambda shifted.sigmal IllTyped 8
    emit_identity directLambda inline-direct.sigmal accepted 8
    emit_identity productArgument product.sigmal accepted 8
    emit_identity higherSort universe.sigmal accepted 8
    emit_identity wrongLevel wrong-level.sigmal IllTyped 8
    emit_identity unused unused.sigmal IllTyped 8
    emit_identity neutral neutral.sigmal IllTyped 8
    emit_identity alias alias.sigmal accepted 8
    emit_identity changedKey key.sigmal Declarations
    emit_identity changedFamily family.sigmal Declarations
    emit_identity missingKey missing.sigmal Declarations
    emit_identity extraKey extra.sigmal Declarations
    emit_identity swappedSignatures signatures.sigmal Declarations

    cat >> SourceRun.agda <<'AGDA'
  same-argument : bareLambda ≡ groupedLambda
  same-argument = refl

  renamed-binders : renamed ≡ original
  renamed-binders = refl

  with-recorded-roles : checkReadingAt 3 (reading (coreDeclarations order) (Reading.body original))
                          (claimAt (zeroRef order)) ≡ ready accepted
  with-recorded-roles = refl

  changed-endpoint : checkReadingAt 3 (reading (coreDeclarations order) (Reading.body successor))
                       (claimAt (zeroRef order)) ≡ ready rejected
  changed-endpoint = refl

  insufficient-fuel : replayReading order 0 original refl ≡ just unfinished
  insufficient-fuel = refl

  valid-at-one : replayUnit 3 (claimAt (App (nextRef order) (zeroRef order)))
                   (Reading.body successor) (unaryConstructors order) ≡ just accepted
  valid-at-one = refl

  wrong-key : Reading.declarations changedKey ≡ expectedDeclarations order → Impossible
  wrong-key ()

  wrong-result : Reading.declarations changedFamily ≡ expectedDeclarations order → Impossible
  wrong-result ()

  missing-key : Reading.declarations missingKey ≡ expectedDeclarations order → Impossible
  missing-key ()

  extra-key : Reading.declarations extraKey ≡ expectedDeclarations order → Impossible
  extra-key ()

  wrong-signatures : Reading.declarations swappedSignatures ≡ expectedDeclarations order → Impossible
  wrong-signatures ()
AGDA

    case_source "$source_unit" | sed '/^Unary = /s/};/Zero; };/' > duplicate.sigmal
    if ./read-identity < duplicate.sigmal > duplicate.term 2> duplicate.error; then
        printf 'Accepted a duplicate constructor in %s\n' "$order" >&2
        exit 1
    fi
    grep -F 'duplicate constructor Unary.Zero' duplicate.error >/dev/null
done

printf '\nmodule PackageDomain where\n  original one changed : Packages.Input\n  original = ' >> SourceRun.agda
cat package.term >> SourceRun.agda
printf '  one = ' >> SourceRun.agda
cat one.term >> SourceRun.agda
printf '  changed = ' >> SourceRun.agda
./proof-package --changed-domain --agda >> SourceRun.agda
cat >> SourceRun.agda <<'AGDA'
  original-source : Packages.elaborate 3 original ≡ ready Cases-zeroFirst.original
  original-source = refl

  successor-source : Packages.elaborate 3 one ≡ ready Cases-zeroFirst.successor
  successor-source = refl

  same-declarations : Packages.Input.families changed ≡ expectedDeclarations zeroFirst
  same-declarations = refl

  wrong-domain : Packages.check 3 changed exported ≡ ready rejected
  wrong-domain = refl

module ImportClaims where
  badWitness unused badBody direct wrongDomain unusedDomain : Packages.Input
  aliasChain linkedAlias badAlias badLambda defined localProof nested : Packages.Input
  inlineId badArgument discarded dependent computed localType : Packages.Input
  passed badBodyType badBinder localResult bodyCall : Packages.Input
  firstType nextType secondValue : Packages.Input
AGDA
./proof-package --import-checks >> SourceRun.agda
cat >> SourceRun.agda <<'AGDA'

  function-position : Packages.check 3 inlineId (U 1) ≡ ready accepted
  function-position = refl

  domain-mismatch : Packages.check 3 badArgument (U 1) ≡ ready rejected
  domain-mismatch = refl

  discarded-argument : Packages.check 3 discarded (U 1) ≡ ready rejected
  discarded-argument = refl

  endo = Pi (U 0) (U 0)

  dependent-result : Packages.check 3 dependent endo ≡ ready accepted
  dependent-result = refl

  computed-type : Packages.check 3 computed endo ≡ ready accepted
  computed-type = refl

  needs-reduction : Packages.check 0 computed endo ≡ ready unfinished
  needs-reduction = refl

  local-type : Packages.check 3 localType endo ≡ ready accepted
  local-type = refl

  lambda-argument : Packages.check 3 passed endo ≡ ready accepted
  lambda-argument = refl

  invalid-body : Packages.check 3 badBodyType endo ≡ invalid
  invalid-body = refl

  invalid-domain : Packages.check 3 badBinder (U 1) ≡ invalid
  invalid-domain = refl

  local-result : Packages.check 3 localResult endo ≡ ready accepted
  local-result = refl

  body-needs-reduction : Packages.check 0 bodyCall endo ≡ FamilyConstructors.unfinished
  body-needs-reduction = refl

  body-retried : Packages.check 3 bodyCall endo ≡ ready accepted
  body-retried = refl

  takeFirst = Pi (U 0) (Pi endo (U 0))
  takeSecond = Pi (U 0) (Pi endo endo)

  first-slot : Packages.check 4 firstType takeFirst ≡ ready accepted
  first-slot = refl

  neighbouring-slot : Packages.check 4 nextType takeSecond ≡ ready rejected
  neighbouring-slot = refl

  second-slot : Packages.check 4 secondValue takeSecond ≡ ready accepted
  second-slot = refl

  changed-request : Packages.check 4 secondValue takeFirst ≡ ready rejected
  changed-request = refl

  direct-proof : Packages.check 1 direct identityType ≡ ready accepted
  direct-proof = refl

  mismatched-domain : Packages.check 1 wrongDomain identityType ≡ ready rejected
  mismatched-domain = refl

  ignored-binder : Packages.check 1 unusedDomain (Pi (U 0) (U 1)) ≡ ready rejected
  ignored-binder = refl

  aliased-proof : Packages.check 4 aliasChain identityType ≡ ready accepted
  aliased-proof = refl

  linked-alias : Packages.check 4 linkedAlias identityType ≡ ready accepted
  linked-alias = refl

  wrong-alias-level : Packages.check 4 badAlias identityType ≡ invalid
  wrong-alias-level = refl

  wrong-aliased-domain : Packages.check 4 badLambda identityType ≡ ready rejected
  wrong-aliased-domain = refl

  named-definition : Packages.check 4 defined identityType ≡ ready accepted
  named-definition = refl

  nested-let : Packages.check 4 localProof identityType ≡ ready accepted
  nested-let = refl

  nested-product : Packages.check 4 nested (Pi (U 0) identityType) ≡ ready accepted
  nested-product = refl

  wrong-witness : Packages.check 3 badWitness (U 1) ≡ ready rejected
  wrong-witness = refl

  unused-control : Packages.check 3 unused (U 1) ≡ ready accepted
  unused-control = refl

  unused-body : Packages.check 3 badBody (U 1) ≡ ready rejected
  unused-body = refl

module PinnedImports where
  import LocalSiteReplay as Local
  import SiteBindings as Bindings
  import RecordIdentity as Identity
  open import Agda.Builtin.Maybe using (Maybe; just; nothing)
  import RecordFieldComparison as Field
  import ClosedSymbols as Key
  open Local.Owner Nat Nat Local.Anchor using (Origin; at)

  site : Nat → Nat → Origin
  site u d = at u d (Local.brand Local.first) Local.first

  data Check : Set where
    outcomes : Bool → Field.Attempt Bool → Field.Attempt Bool → FunctionNormalization.Outcome → Check
    annotation : Field.Attempt Bool → Field.Attempt Bool →
                 FunctionNormalization.Outcome → Maybe FunctionNormalization.Outcome → Check

  written : Origin → Origin → Origin → Origin → Origin → Check
  written a b c x y = annotation R.Proof.Domain.result R.Proof.Result.result R.replay R.client
    where
    module R = Identity.Written Bindings.sameOrigin (Key.local a) (Key.local b) (Key.local c)
      (Key.local x) (Key.local y)

  compareSites : Origin → Origin → Check
  compareSites x y = outcomes R.verdict R.result R.combined R.replay
    where
    module R = Identity.At Bindings.sameOrigin (Key.local x) (Key.local y)

  samePath differentUnits direct renumbered differentOwners : Check
  repackedFirst repackedSecond repackedApart : Check
  aliasBody wrongBody wrongInput wrongOutput : Check
  otherInput otherOutput otherProof freshBody : Check
AGDA
./proof-package --site-checks >> SourceRun.agda
cat >> SourceRun.agda <<'AGDA'

  same = outcomes true (Field.done true) Field.invalid accepted
  distinct = outcomes false (Field.done false) (Field.done true) rejected

  shared : samePath ≡ same
  shared = refl

  copy : differentUnits ≡ distinct
  copy = refl

  direct-and-forwarded : direct ≡ same
  direct-and-forwarded = refl

  private-slots : renumbered ≡ same
  private-slots = refl

  other-introduction : differentOwners ≡ distinct
  other-introduction = refl

  first-through-pair : repackedFirst ≡ same
  first-through-pair = refl

  second-through-pair : repackedSecond ≡ same
  second-through-pair = refl

  still-distinct : repackedApart ≡ distinct
  still-distinct = refl

  three-aliases : aliasBody ≡ annotation (Field.done true) (Field.done true) accepted (just accepted)
  three-aliases = refl

  changed-annotation : wrongBody ≡ annotation (Field.done false) (Field.done false) rejected nothing
  changed-annotation = refl

  changed-input : wrongInput ≡ annotation (Field.done false) (Field.done true) rejected nothing
  changed-input = refl

  changed-output : wrongOutput ≡ annotation (Field.done true) (Field.done false) rejected nothing
  changed-output = refl

  valid-elsewhere = annotation (Field.done true) (Field.done true) accepted (just rejected)
  other-domain : otherInput ≡ valid-elsewhere
  other-domain = refl

  other-codomain : otherOutput ≡ valid-elsewhere
  other-codomain = refl

  other-site : otherProof ≡ valid-elsewhere
  other-site = refl

  new-introduction : freshBody ≡ annotation (Field.done false) (Field.done false) rejected nothing
  new-introduction = refl

module Premises where
  given function guessed narrowed omitted zeroUse oneUse : Packages.Input
AGDA
./proof-package --premise-checks >> SourceRun.agda
cat >> SourceRun.agda <<'AGDA'
  -- Under n, then h or the input of h, P n is Same Unary Zero n.
  resultAtN = atEndpoints (var 3) (var 6) (var 5) (var 1)
  requested = Pi (var 4) (Pi (Pi (var 5) resultAtN) resultAtN)

  request : (r : Packages.Input) → Packages.Input.families r ≡ expectedDeclarations zeroFirst →
            Term → Result FunctionNormalization.Outcome
  request r@(Packages.package ds term) refl = Packages.check 3 r

  takes-proof : request given refl requested ≡ ready accepted
  takes-proof = refl

  returns-function : request function refl requested ≡ ready rejected
  returns-function = refl

  assumes-zero : request guessed refl requested ≡ ready rejected
  assumes-zero = refl

  changed-premise : request narrowed refl requested ≡ ready rejected
  changed-premise = refl

  missing-premise : request omitted refl requested ≡ ready rejected
  missing-premise = refl

  -- The client imports the theorem and defines the argument function locally.
  atZero : request zeroUse refl exported ≡ ready accepted
  atZero = refl

  one = App (var 2) (var 3)
  atOne : request oneUse refl (atEndpoints (var 1) (var 4) (var 3) one) ≡ ready rejected
  atOne = refl

module RecordCases where
  import RecordProjectionReplay as R
  import FamilyConstructors as F
  open import RecordFieldComparison using (Field; labelled; Attempt; done)
  import RecordFieldComparison as Rows

  use : (ds : List Declaration) → ds ≡ expectedDeclarations zeroFirst →
        R.Selector → Term → List Field → List Field → Term → Result (Attempt Bool)
  use ds refl fn n row entries claim = contextAfter 2 nil ds F.>>= λ Γ →
    ready (R.call 2 Γ fn n row entries claim)
AGDA
./proof-package --record-checks >> SourceRun.agda
cat >> SourceRun.agda <<'AGDA'
  supplied : valid ≡ ready (done true)
  supplied = refl

  at-one : falseProof ≡ ready Rows.invalid
  at-one = refl

  different-name : wrongKey ≡ ready Rows.invalid
  different-name = refl

  changed-row : wrongAnnotation ≡ ready (done false)
  changed-row = refl

  not-text : byteKey ≡ ready Rows.invalid
  not-text = refl

  too-many-fields : extraField ≡ ready Rows.invalid
  too-many-fields = refl

  changed-claim : changedClaim ≡ ready (done false)
  changed-claim = refl

  by-key : reversed ≡ ready (done true)
  by-key = refl

  check-both : unusedProof ≡ ready Rows.invalid
  check-both = refl

  check-generically : wrongEndpoint ≡ ready Rows.invalid
  check-generically = refl
AGDA

printf '\nmodule ImplicitResult where\n' >> SourceRun.agda
unit_case() {
    printf '%s' "$2" > case.sigmal
    emit "$1" case.sigmal
}
unit_case mixed 'U = #{ Z; }; n : U = U.Z; D = #{};'
unit_case blank ''
unit_case zeroLets 'unit = #{ Only; };'
unit_case definitions 'unit = #{ Only; }; test : unit = unit.Only;'
unit_case twoLets 'D = #{ unit; }; unit : D = D.unit; x : D = unit;'
unit_case other 'unit = #{ Only; }; test : unit = unit.Only; test'
unit_case bad 'unit = #{ Only; }; test : $ { 0 } = unit.Only;'

cat >> SourceRun.agda <<'AGDA'
  emptyInput : checkWithUnitAt blank (App (var 1) (var 2)) ≡ ready accepted
  emptyInput = refl

  -- With the source family and constructor in scope, outside any local lets.
  expected = App (var 3) (var 4)

  mixedResult : checkWithUnitAt mixed (App (var 5) (var 6)) ≡ ready accepted
  mixedResult = refl

  afterFamily : checkWithUnitAt zeroLets expected ≡ ready accepted
  afterFamily = refl

  afterTwoLets : checkWithUnitAt twoLets expected ≡ ready accepted
  afterTwoLets = refl

  underDefinitions : checkWithUnitAt definitions expected ≡ ready accepted
  underDefinitions = refl

  localValue : checkWithUnitAt other (var 1) ≡ ready accepted
  localValue = refl

  otherFamily : checkWithUnitAt other expected ≡ ready rejected
  otherFamily = refl

  badDefinition : checkWithUnitAt bad expected ≡ ready rejected
  badDefinition = refl
AGDA

# Compare the signatures before checking the callback in the unit body.
printf '\nmodule ConstructorTables where\n  open import FunctionTyping using (local)\n' >> SourceRun.agda
table_case() {
    sed -n '/^Unary = /p' "$source_unit" > declarations.sigmal
    printf '%s\n' "$2" >> declarations.sigmal
    check_table "$1" declarations.sigmal "${3:-0}"
}
table_case emptyFamily 'D = \ (A : $ { 0 }) (x : A) -> $ { 0 } = #{};'
table_case originalAck 'D = \ (n : Unary) -> $ { 0 } = #{ Ack; };'
table_case staleAck 'D = \ (n : Unary) -> $ { 0 } = #{ Ack; Reset : D Unary.Zero; };'
table_case repairedAck 'D = \ (n : Unary) -> $ { 0 } = #{
    Ack : \ (m : Unary) -> D m; Reset : D Unary.Zero;
};'
table_case childOnly 'D = \ (n : Unary) -> $ { 0 } = #{
    Step : (Unary -> D Unary.Zero) -> D n;
};'
child_call=$examples/recursive-call.sigmal
check_table child "$child_call"
sed 's/D.Tip (Unary.Next Unary.Zero)/D.Tip Unary.Zero/' "$child_call" > wrong-tag.sigmal
check_table wrongTag wrong-tag.sigmal
sed 's/D tag k/D tag i/' "$child_call" > escaped-tag.sigmal
check_table escapedIndex escaped-tag.sigmal
cat >> SourceRun.agda <<'AGDA'
  one = App (var 3) (var 4)
  atTag = App (App (var 2) one) (var 4)
  swapped = App (App (var 2) (var 4)) one

  call : checkReadingAt 0 child atTag ≡ ready accepted
  call = refl

  swapped-claim : checkReadingAt 0 child swapped ≡ ready rejected
  swapped-claim = refl

  wrong-callback : checkReadingAt 0 wrongTag atTag ≡ ready rejected
  wrong-callback = refl

  dangling-index : checkReadingAt 0 escapedIndex atTag ≡ unavailable
  dangling-index = refl
AGDA
table_case negativeField 'D = #{ C : (D -> Unary) -> D; };'
table_case hiddenNegative 'D = #{ C : ((D -> Unary) -> D) -> D; };'
table_case nestedSelf 'D = \ (A : $ { 0 }) -> $ { 0 } = #{ C : D (D A); };'
table_case tooLarge 'D = \ (A : $ { 0 }) -> $ { 0 } = #{ C : \ (B : $ { 0 }) -> D B; };'
table_case highParameter 'D = \ (A : $ { 2 }) -> $ { 0 } = #{ Empty; };'
table_case highDomain 'D = \ (t : Unary) -> $ { 2 } = #{ C(f : $ { 1 } -> Unary); };'
table_case domainTooLarge 'D = \ (t : Unary) -> $ { 1 } = #{ C(f : $ { 1 } -> Unary); };'
sed -n '/^Lift01 = /,/^};/p; /^Eq1 = /,/^};/p' "$examples/finite-lift.sigmal" > lift.sigmal
check_table liftFamilies lift.sigmal
check_table packed "$examples/packed-type.sigmal"
sed 's/[$] { 1 }/$ { 0 }/' "$examples/packed-type.sigmal" > too-small.sigmal
check_table tooSmall too-small.sigmal
check_table quotedKeys "$examples/quoted-constructors.sigmal"
emit wide "$examples/wide-universe.sigmal"
cat >> SourceRun.agda <<'AGDA'
  open import FunctionTyping using (_⊢_∶_; universe′; let′; variable′; hereD)

  open import Agda.Builtin.String using (primStringFromList)
  open import Agda.Builtin.Char using () renaming (primNatToChar to chr)

  lastKey = primStringFromList (chr 0 ∷ chr 49 ∷ chr 34 ∷ chr 92 ∷ chr 10 ∷ chr 58 ∷ chr 58 ∷ [])
  exact-keys : quotedKeys ≡ reading
    (decl (result (U 0))
      (keyed (primStringFromList (chr 233 ∷ [])) (result (var 0)) ∷
       keyed (primStringFromList (chr 101 ∷ chr 769 ∷ [])) (result (var 0)) ∷
       keyed "" (result (var 0)) ∷ keyed lastKey (result (var 0)) ∷ []) ∷ [])
    (var 2)
  exact-keys = refl

  -- Use the typing rules directly. RawEquality.natEq would count down from 2^64.
  wide-type : nil ⊢ Reading.body wide ∶ U 0x10000000000000000
  wide-type = let′ (universe′ _) (universe′ _) (variable′ hereD)

  packed-type : checkReadingAt 0 packed (App (var 1) (var 4)) ≡ ready accepted
  packed-type = refl

  storage-bound : Tables.derive 0 nil (Reading.declarations tooSmall) ≡ invalid
  storage-bound = refl
AGDA
table_case productResult 'D = \ (A : $ { 0 }) -> A -> $ { 0 } = #{};'
table_case computedSort 'D = \ (i : Unary) -> (\ (_ : Unary) -> $ { 1 } = $ { 0 }) i = #{ Here; };' 4
table_case exposedChild 'D = #{ Leaf; C(x : (\ (T : $ { 0 }) -> $ { 0 } = T) D); };' 4
table_case negativeChild 'D = #{ C(x : (\ (T : $ { 0 }) -> $ { 0 } = T -> Unary) D); };' 4
table_case ignoredDomain 'D = #{ C(x : (\ (_ : $ { 0 }) -> $ { 0 } = Unary) (D -> Unary)); }; D.C Unary.Zero' 4
table_case fieldScope 'D = \ (i : Unary) -> $ { 0 } = #{
    C : \ (k : (\ (_ : Unary) -> $ { 0 } = Unary) i) -> D k;
};' 4
check_table computed "$examples/computed-constructor.sigmal" 4
sed 's/= k) Unary.Zero/= k) i/' "$examples/computed-constructor.sigmal" > lost-argument.sigmal
check_table lostArgument lost-argument.sigmal 4
sed 's/-> Unary = k/-> (\\ (_ : Unary) -> $ { 0 } = Unary) i = k/' "$examples/computed-constructor.sigmal" > lost-annotation.sigmal
check_table lostAnnotation lost-annotation.sigmal 4
# A discarded family application contributes no child, but its arguments must check.
discarded_child=$examples/discarded-child.sigmal
check_table discardedChild "$discarded_child" 4
sed 's/(Unary.Next tag)/Unary/' "$discarded_child" > wrong-child.sigmal
check_table wrongChild wrong-child.sigmal 4
sed 's/= k) Unary.Zero/= k) Unary/' "$examples/computed-constructor.sigmal" > wrong-discard.sigmal
check_table wrongDiscard wrong-discard.sigmal 4
sed 's/= Unary) i = k/= Unary) Unary = k/' lost-annotation.sigmal > wrong-annotation.sigmal
check_table discardedAnnotation wrong-annotation.sigmal 4
cat >> SourceRun.agda <<'AGDA'
  computed-call : checkReadingAt 4 computed (App (App (var 2) (var 4)) one) ≡ ready accepted
  computed-call = refl

  ignored-index : checkReadingAt 4 lostArgument (App (App (var 2) (var 4)) one) ≡ unavailable
  ignored-index = refl

  ignored-annotation : checkReadingAt 4 lostAnnotation (App (App (var 2) (var 4)) one) ≡ unavailable
  ignored-annotation = refl

  -- Changing tag inside the unused argument cannot shorten the prefix.
  keeps-tag : checkReadingAt 4 discardedChild (App (App (var 2) (var 4)) one) ≡ ready accepted
  keeps-tag = refl

  wrong-child : Tables.derive 4 nil (Reading.declarations wrongChild) ≡ invalid
  wrong-child = refl

  wrong-discard : Tables.derive 4 nil (Reading.declarations wrongDiscard) ≡ invalid
  wrong-discard = refl

  discarded-in-annotation : Tables.derive 4 nil (Reading.declarations discardedAnnotation) ≡ invalid
  discarded-in-annotation = refl

  discarded-domain : checkReadingAt 4 ignoredDomain (var 1) ≡ ready accepted
  discarded-domain = refl
AGDA
ordered=$examples/ordered-family.sigmal
check_table ordered "$ordered" 6
sed 's/= T;/= T -> T;/' "$ordered" > changed-parameter.sigmal
check_table changedParameter changed-parameter.sigmal 6
sed 's/^N : .* = Unary;/N : $ { 1 } = Unary;/' "$ordered" > wrong-level.sigmal
check_table wrongAliasLevel wrong-level.sigmal 6
check_table valueIndex "$examples/local-index.sigmal" 4
table_case beforeFamily 'unused : $ { 0 } = $ { 0 }; D = #{}; Unary.Zero' 4
table_case afterFamily 'D = #{}; unused : $ { 0 } = $ { 0 }; Unary.Zero' 4
table_case smallAlias 'Small : $ { 1 } = $ { 0 };
Box = \ (A : Small) -> Small = #{ Keep(x : A); }; Box.Keep Unary Unary.Zero' 4
table_case largeField 'Small : $ { 1 } = $ { 0 };
Box = \ (A : Small) -> Small = #{ Keep(B : $ { 0 }); };' 4
table_case hiddenDomain 'Hide = \ (T : $ { 0 }) -> $ { 0 } = T -> Unary;
D = #{ Bad(x : Hide D); };' 4
cat >> SourceRun.agda <<'AGDA'
  -- Wrap, Box, N, Next, Zero, Unary, I. The final let binds z inside the body.
  boxUnary = App (var 1) (var 5)

  ordered-call : checkReadingAt 6 ordered boxUnary ≡ ready accepted
  ordered-call = refl

  ordered-alias : checkReadingAt 6 ordered (App (var 1) (var 2)) ≡ ready accepted
  ordered-alias = refl

  wrong-claim : checkReadingAt 6 ordered (var 5) ≡ ready rejected
  wrong-claim = refl

  wrong-level : checkReadingAt 6 wrongAliasLevel boxUnary ≡ invalid
  wrong-level = refl

  index-zero : checkReadingAt 4 valueIndex (App (var 1) (var 4)) ≡ ready accepted
  index-zero = refl

  index-one : checkReadingAt 4 valueIndex (App (var 1) (App (var 3) (var 4))) ≡ ready rejected
  index-one = refl

  need-reduction : Tables.derive 0 nil (Reading.declarations ordered) ≡ FamilyConstructors.unfinished
  need-reduction = refl

  lost-parameter : checkReadingAt 6 changedParameter boxUnary ≡ unavailable
  lost-parameter = refl

  invalid-prefix : checkReadingAt 4 beforeFamily (var 4) ≡ invalid
  invalid-prefix = refl

  invalid-body : checkReadingAt 4 afterFamily (var 3) ≡ ready rejected
  invalid-body = refl

  alias-call : checkReadingAt 4 smallAlias (App (var 1) (var 5)) ≡ ready accepted
  alias-call = refl

  storage-through-alias : Tables.derive 4 nil (Reading.declarations largeField) ≡ invalid
  storage-through-alias = refl

  negative-through-definition : Tables.derive 4 nil (Reading.declarations hiddenDomain) ≡ invalid
  negative-through-definition = refl
AGDA
qualified=$examples/qualified-constructors.sigmal
check_table qualified "$qualified" 4
sed 's/(Fixed Unary z)\.Mark/Fixed.Mark Unary z/; s/J\.Mark z/Indexed.Mark Unary z/' "$qualified" > explicit-mark.sigmal
./read-identity < explicit-mark.sigmal > explicit-mark.term
cmp reading.term explicit-mark.term
sed 's/J\.Mark z/(Indexed Unary z).Mark/' "$qualified" > indexed-mark.sigmal
reject_receiver_index() {
    if ./read-identity < "$1" > bad.term 2> bad.error; then
        printf 'Carried a receiver index into a constructor field in %s\n' "$1" >&2
        exit 1
    fi
    test ! -s bad.term
    grep -F 'receiver supplies an index' bad.error >/dev/null
    test "$(./read-identity --derive < "$1")" = invalid
}
reject_receiver_index indexed-mark.sigmal
sed 's/box\.tools\.F\.Mark z/(box.tools.F z).Mark/' "$nested" > nested-index.sigmal
reject_receiver_index nested-index.sigmal
sed 's/^J : Unary -> [$] { 0 }/J : Unary -> $ { 1 }/' "$qualified" > wrong-alias.sigmal
emit wrongAlias wrong-alias.sigmal
cat >> SourceRun.agda <<'AGDA'
  open import Agda.Builtin.Maybe using (nothing)
  open import ConstructorScope using (module Qualification)
  -- Nearest first: Mark, Indexed, Mark, Fixed, Next, Zero, Unary.
  arguments = var 6 ∷ var 5 ∷ []
  boundary : Tables.Installed → Bool
  boundary (installed (0 ∷ f ∷ i ∷ []) Γ)
      with Qualification.qualify f (var 2) arguments | Qualification.qualify i (var 0) arguments
  ... | just (App (App (var 2) (var 6)) (var 5)) | nothing = true
  ... | _ | _ = false
  boundary _ = false

  stop-before-index : (Tables.derive 4 nil (Reading.declarations qualified)
                       FamilyConstructors.>>= λ t → ready (boundary t)) ≡ ready true
  stop-before-index = refl

  atZero = App (App (var 1) (var 6)) (var 5)
  qualified-call : checkReadingAt 4 qualified atZero ≡ ready accepted
  qualified-call = refl

  check-alias : checkReadingAt 4 wrongAlias atZero ≡ ready rejected
  check-alias = refl
AGDA
projected=$examples/projected-constructors.sigmal
check_table projected "$projected" 6
sed 's/^api = .*/F : Unary -> $ { 0 } = Fixed Unary; I : Unary -> $ { 0 } = Indexed Unary; z : Unary = Unary.Zero;/
s/api\.fixed/F/g; s/api\.indexed/I/g; s/api\.z/z/g' "$projected" > projected-locals.sigmal
./read-identity < projected-locals.sigmal > projected-locals.term
cmp reading.term projected-locals.term
sed 's/fixed = Fixed Unary; indexed = Indexed Unary/fixed = Indexed Unary; indexed = Fixed Unary/
s/^p : Fixed /p : Indexed /' "$projected" > swapped-fields.sigmal
reject_receiver_index swapped-fields.sigmal
sed '/^p : /d' swapped-fields.sigmal > swapped-call.sigmal
check_table swappedCall swapped-call.sigmal 6
cat >> SourceRun.agda <<'AGDA'
  projected-call : checkReadingAt 6 projected atZero ≡ ready accepted
  projected-call = refl

  swapped-result : checkReadingAt 6 swappedCall (App (App (var 3) (var 6)) (var 5)) ≡ ready accepted
  swapped-result = refl
  wrong-export : checkReadingAt 6 swappedCall atZero ≡ ready rejected
  wrong-export = refl

  module ThroughRecord where
    import RawTerms true as R
    import RawConversion true as C
    import RawTyping true as T
    import RecordReplay as Test
    open R using (on; RCons; RNil; Rec; Get)
    open import TargetEmbedding using (embed)
    open import FunctionEmbedding using (context)

    -- The fields fixed, indexed and z have keys 0, 1 and 2.
    row : Nat → R.Term
    row n = RCons on 0 (R.Pi (R.var n) (C.U 0))
             (RCons on 1 (R.Pi (R.var (suc n)) (C.U 0))
             (RCons on 2 (R.var (suc (suc n))) (RNil on)))

    -- Replace the three locals in the emitted body by projections of api.
    fields : R.Sub
    fields 0 = Get on 2 (R.var 0)
    fields 1 = Get on 1 (R.var 0)
    fields 2 = Get on 0 (R.var 0)
    fields (suc (suc (suc i))) = R.var (suc i)

    -- Changing the context can change api.indexed. The emitted body must
    -- still check at the concrete family in every context.
    tryMark : Term → T.Context → List Test.Verdict
    tryMark rest Δ = atType (R.App (R.var 2) (R.var 7)) ∷ atType (fields 1) ∷ []
      where
        atType : R.Term → Test.Verdict
        atType family = Test.replay 8 Δ (R.App family (fields 0)) (R.sub fields (embed rest))

    -- Keep the three source lets. Store z first to test selection by key.
    compareChoices : Tables.Installed → Term → Result (List (List Test.Verdict))
    compareChoices (installed (0 ∷ 2 ∷ 1 ∷ []) Γ) (Let A a (Let B b (Let Z seed rest))) =
      ready (tryMark rest (T.local Δ api (pack 2 1)) ∷ tryMark rest (T.local Δ api (pack 1 2)) ∷
             tryMark rest (T.param Δ api) ∷ [])
      where
        Δ = context Γ
        api = row 6
        pack : Nat → Nat → R.Term
        pack i j = R.Let (embed A) (embed a) (R.Let (embed B) (embed b)
          (R.Let (embed Z) (embed seed) (Rec on (2 ∷ 0 ∷ 1 ∷ []) (row 9)
            (R.var 0 R.▹ R.var i R.▹ R.var j R.▹ R.end))))
    compareChoices _ _ = invalid

    bothTypes = Test.accepted ∷ Test.accepted ∷ []
    concreteOnly = Test.accepted ∷ Test.rejected ∷ []
    visible-swapped-abstract : (Tables.derive 6 nil (Reading.declarations projected)
      FamilyConstructors.>>= λ t → compareChoices t (Reading.body projected)) ≡
      ready (bothTypes ∷ concreteOnly ∷ concreteOnly ∷ [])
    visible-swapped-abstract = refl

    -- An opaque projection cannot reduce to a declared family with arguments.
    open import ProjectionIdentity using (Blocked; follow; still)
    noFamilyHead : ∀ {k r t} → Blocked r → C.Steps (Get on k r) t → C.Neutral t → C.Empty
    noFamilyHead h ps q with follow h ps
    ... | still _ with q
    ...   | ()

AGDA
receiver=$examples/computed-receiver.sigmal
check_table chosen "$receiver" 6
# In put, replace the argument n with its type Unary. Keep the selected constructor.
printf '\n  badArgument : Reading\n  badArgument = ' >> SourceRun.agda
sed 's/(Let (Pi (var 6) (U 0)) (App (var 1) (var 0))/(Let (Pi (var 6) (U 0)) (App (var 1) (var 6))/' reading.term >> SourceRun.agda
# A different function of the same type still leaves a well-typed let.
printf '\n  otherChoice : Reading\n  otherChoice = ' >> SourceRun.agda
sed 's/(App (var 2) (var 5))/(Lam (var 5) (U 0) (var 6))/' reading.term >> SourceRun.agda
sed 's/(choose n)/(choose Unary)/' "$receiver" > bad-argument.sigmal
sed 's/(choose n)\.Mark n/(choose n n).Mark/' "$receiver" > supplied-index.sigmal
for source in bad-argument.sigmal supplied-index.sigmal; do
    if ./read-identity < "$source" > failed.term 2> failed.error; then
        printf 'Accepted invalid receiver in %s\n' "$source" >&2
        exit 1
    fi
    test ! -s failed.term
    test "$(./read-identity --derive < "$source")" = invalid
done
table_case computedField 'choose = \ (_ : Unary) -> $ { 0 } = Unary;
D = \ (i : Unary) -> $ { 0 } = #{ At : D (choose Unary.Zero).Zero; };
D.At' 6
cat >> SourceRun.agda <<'AGDA'
  -- Outside the lets for choose and put: Mark, Indexed, Next, Zero, Unary.
  chosenType = App (App (var 1) (var 4)) (var 3)
  computed-receiver : checkReadingAt 6 chosen chosenType ≡ ready accepted
  computed-receiver = refl

  open import FunctionTyping using (local)
  -- In put: n, choose, Mark, Indexed, Next, Zero, Unary. The inner let shifts Mark and Unary.
  module Choice = FC.Declarations.Using String primStringEquality
  followsChoice : Tables.Installed → Term → Result Bool
  followsChoice (installed (0 ∷ 1 ∷ []) Γ)
    (Let T f (Let _ (Lam A _ (App (Let R r (App (var 3) (var 7))) (var 0))) _)) =
      Choice.compareTerms 6 Δ r R Δ (App (var 3) (var 6)) R (Choice.outerImages Δ 0)
    where Δ = param (local Γ T f) A
  followsChoice _ _ = invalid

  mark-at-chosen-family : (Tables.derive 6 nil (Reading.declarations chosen)
    FamilyConstructors.>>= λ t → followsChoice t (Reading.body chosen)) ≡ ready true
  mark-at-chosen-family = refl

  other-well-typed : checkReadingAt 6 otherChoice chosenType ≡ ready accepted
  other-well-typed = refl
  wrong-family : (Tables.derive 6 nil (Reading.declarations otherChoice)
    FamilyConstructors.>>= λ t → followsChoice t (Reading.body otherChoice)) ≡ ready false
  wrong-family = refl

  discarded-argument : checkReadingAt 6 badArgument chosenType ≡ ready rejected
  discarded-argument = refl

  -- At, D, choose, Next, Zero, Unary.
  in-signature : checkReadingAt 6 computedField (App (var 1) (var 4)) ≡ ready accepted
  in-signature = refl
AGDA
table_case otherHead 'D = #{ C : Unary; };'
table_case otherSort 'D = \ (A : $ { 0 }) -> A = #{};'
table_case dependent 'F = \ (x : Unary) -> $ { 0 } = #{};
D = \ (t : Unary) (mark : F t) (i : Unary) (j : F i) -> $ { 0 } = #{
    Carry : \ (k : Unary) (p : F k) (adapt : F t -> F k) -> D t mark k p;
};'
sed 's/adapt : F t/adapt : F i/' declarations.sigmal > lost-index.sigmal
check_table lostIndex lost-index.sigmal
sed 's/D t mark k p;/D t mark k k;/' declarations.sigmal > wrong-index-type.sigmal
check_table wrongIndexType wrong-index-type.sigmal

# Read three independent one-declaration units. Both constructors have type Signal.
base_signal=$examples/signal-value.sigmal
sed 's/Idle; Ready;/Ready; Idle;/' "$base_signal" > reversed-signal.sigmal
sed 's/^Signal\.Ready$/Signal.Idle/' reversed-signal.sigmal > idle-signal.sigmal
printf '\nmodule SignalUnits where\n' >> SourceRun.agda
check_table readyFirstUnit "$base_signal"
check_table readySecondUnit reversed-signal.sigmal
check_table idleSecondUnit idle-signal.sigmal

cat >> SourceRun.agda <<'AGDA'
  module Keys = FC.Declarations.Using String primStringEquality

  compareExports : Reading → Reading → Result Bool
  compareExports (reading (familyItem l ∷ []) a) (reading (familyItem r ∷ []) b) =
    Keys.compareExports 0 nil l a (var 2) r b (var 2)
  compareExports _ _ = invalid

  -- Each unit has two constructor bindings above its own Signal type.
  resolved-slots : (Reading.body readyFirstUnit ∷ Reading.body readySecondUnit ∷
                    Reading.body idleSecondUnit ∷ []) ≡ (var 0 ∷ var 1 ∷ var 0 ∷ [])
  resolved-slots = refl

  reordered-ready : compareExports readyFirstUnit readySecondUnit ≡ ready true
  reordered-ready = refl

  same-slot-wrong-key : compareExports readyFirstUnit idleSecondUnit ≡ ready false
  same-slot-wrong-key = refl

  well-formed-idle : compareExports idleSecondUnit idleSecondUnit ≡ ready true
  well-formed-idle = refl

AGDA

stamp=$examples/shadowed-stamp.sigmal
sed 's/Mark(tag : Unary);/Mark : \\ (stored : Unary) -> Stamp tag;/' "$stamp" > explicit-stamp.sigmal
sed -e 's/(stored : Unary)/(tag : Unary)/' -e 's/^Stamp\.Mark Unary\.Zero /Stamp.Mark /' \
    explicit-stamp.sigmal > indexed-stamp.sigmal
sed 's/Stamp tag;/Stamp;/' explicit-stamp.sigmal > missing-stamp-index.sigmal
sed 's/Stamp tag;/Stamp tag tag;/' explicit-stamp.sigmal > extra-stamp-index.sigmal
printf '\nmodule StampUnits where\n' >> SourceRun.agda
check_table shorthand "$stamp"
check_table written explicit-stamp.sigmal
check_table indexed indexed-stamp.sigmal
check_table tooFew missing-stamp-index.sigmal
check_table tooMany extra-stamp-index.sigmal

cat >> SourceRun.agda <<'AGDA'
  same-reading : shorthand ≡ written
  same-reading = refl

  -- Under stored, tag, Stamp, Next, Zero, Unary, the implicit tag is slot 1.
  unaryDecl = decl unaryHeader (orderedPair zeroFirst (keyed "Zero" zeroHeader) (keyed "Next" nextHeader))
  stampAt : Nat → Declaration
  stampAt i = decl (bind (var 2) (result (U 0)))
    (keyed "Mark" (bind (var 4) (result (App (var 2) (var i)))) ∷ [])

  original-tag : Reading.declarations shorthand ≡ (unaryDecl ∷ stampAt 1 ∷ [])
  original-tag = refl

  stored-tag : Reading.declarations indexed ≡ (unaryDecl ∷ stampAt 0 ∷ [])
  stored-tag = refl

  -- In the final term the slots are Mark, Stamp, Next, Zero, Unary.
  atZero = App (var 1) (var 3)
  atOne = App (var 1) (App (var 2) (var 3))

  uniform-result : checkReadingAt 0 shorthand atZero ≡ ready accepted
  uniform-result = refl

  wrong-uniform-result : checkReadingAt 0 shorthand atOne ≡ ready rejected
  wrong-uniform-result = refl

  indexed-result : checkReadingAt 0 indexed atOne ≡ ready accepted
  indexed-result = refl

  wrong-indexed-result : checkReadingAt 0 indexed atZero ≡ ready rejected
  wrong-indexed-result = refl

  missing-argument : checkReadingAt 0 tooFew atZero ≡ invalid
  missing-argument = refl

  extra-argument : checkReadingAt 0 tooMany atZero ≡ invalid
  extra-argument = refl

module ProofRequest where
  import InterfaceSubstitution as Transfer
  import RecordFieldComparison as Attempts
  import FamilyConstructors as Families
  open import FunctionNormalization using (module WithBudget)
  open import Agda.Builtin.Maybe using (nothing)

  -- Each packet combines a source-read body and explicit core declarations.
  -- The caller pins Unary and Same before interpreting its own references.
  use : (r : Reading) → Reading.declarations r ≡ coreDeclarations zeroFirst →
        Term → Term → Result (Attempts.Attempt Bool)
  use (reading ds t) refl claim wanted = contextAfter 3 nil ds Families.>>= λ Γ → ready
    (Attempts.andThen (Attempts.decision (WithBudget.replay 3 Γ claim t)) λ checked →
     Attempts.andThen (Transfer.atRequested 3 checked wanted) λ where
       (just _) → Attempts.done true
       nothing → Attempts.done false)

  zeroPacket = reading (coreDeclarations zeroFirst) (Reading.body Cases-zeroFirst.original)
  successorPacket = reading (coreDeclarations zeroFirst) (Reading.body Cases-zeroFirst.successor)
  atSuccessor = claimAt (App (nextRef zeroFirst) (zeroRef zeroFirst))

  original-proof : use zeroPacket refl exported exported ≡ ready (Attempts.done true)
  original-proof = refl

  valid-at-successor : use successorPacket refl atSuccessor atSuccessor ≡ ready (Attempts.done true)
  valid-at-successor = refl

  different-claim : use successorPacket refl atSuccessor exported ≡ ready (Attempts.done false)
  different-claim = refl

  false-claim : use successorPacket refl exported atSuccessor ≡ ready Attempts.invalid
  false-claim = refl

original-body : Reading.body Cases-zeroFirst.original ≡ unit (claim idZ z)
original-body = refl

stale-body : replayReading nextFirst 3
  (reading (Reading.declarations Cases-nextFirst.original) (Reading.body Cases-zeroFirst.original))
  refl ≡ just rejected
stale-body = refl

module HeaderLevels where
  -- In the Tele fixture a lambda returns its parameter. Its type moves under that binder.
  teleIdentity : Term → Term
  teleIdentity A = Lam A (ren suc A) (var 0)

  open import FunctionTyping using (_⊢_∶_; universe′)
  import UniformFieldLevels as L
  import HeaderBindings as H
  open import ClosedSymbols using (local)
  open import ConstructorScope using (module UniformLevelScope)
AGDA
./proof-package --level-checks >> SourceRun.agda
cat >> SourceRun.agda <<'AGDA'

  above : nil ⊢ lastDirect ∶ U 0x10000000000000000
  above = universe′ _

  module ClosedLevel where
    open import FunctionConversion using (Both; both)
    open import FunctionTyping using (env; Assigns)
    open import LocalDefinitions using (In; trans; reverse)
    open H.Bindings

    term = H.expand (var 1) (var 0)
    input = term closedLevel

    checked : ∀ {Γ τ} → Assigns L.standard Γ τ →
      Both (Γ ⊢ sub τ input ∶ τ 2)
           (In (env Γ) (sub τ input) (H.build (τ 1) (τ 0) 2))
    checked p = L.transferResult 1 L.standard (var 2) input {H.build (var 1) (var 0) 2} p refl

    -- Use the installed constructors to recover the count before checking the claim.
    onlyCount : ∀ b n → In (env (Δ b)) (sub (σ b) input) (H.build (σ b 1) (σ b 0) n) → n ≡ 2
    onlyCount b n eq with checked (fits b)
    ... | both _ atTwo = countUnique b n 2 (trans (reverse eq) atTwo)

    atClaim : ∀ b n → In (env (Δ b)) (sub (σ b) input) (H.build (σ b 1) (σ b 0) n) →
              nil ⊢ U n ∶ closedClaim
    atClaim b n eq rewrite onlyCount b n eq = universe′ 2

    unused : L.normal 1 L.standard (var 2) (term badLocalLevel) ≡ invalid
    unused = refl

    sameLevel : tooHighLevel ≡ closedLevel
    sameLevel = refl

    wrongClaim : L.normal 0 nil tooHighClaim (U 2) ≡ invalid
    wrongClaim = refl

  parameterSlot : atParameter ≡ UniformLevelScope.levelOfU
  parameterSlot = refl

  indexSlot : atIndex ≡ UniformLevelScope.levelOfIndex
  indexSlot = refl

  fits : L.levels (L.check 0 atParameter L.u L.u) ≡ ready (L.next L.uniform ∷ L.uniform ∷ [])
  fits = refl

  indexEscapes : L.check 0 atIndex L.u L.u ≡ invalid
  indexEscapes = refl

  wrongType : L.underNat 0 atFunction ≡ invalid
  wrongType = refl

  fixedLevel : L.underNat 0 atZero ≡ ready (L.next L.bottom)
  fixedLevel = refl

  tooSmall : L.check 0 atZero L.u L.u ≡ invalid
  tooSmall = refl

  hiddenIndex : L.check 1 ignoreIndex L.u L.u ≡ L.check 0 atParameter L.u L.u
  hiddenIndex = refl

  needReduction : L.underNat 0 ignoreIndex ≡ FamilyConstructors.unfinished
  needReduction = refl

  retainedIndex : L.underNat 1 useIndex ≡ invalid
  retainedIndex = refl

  wrongInitializer : L.underNat 1 ignoreFunction ≡ invalid
  wrongInitializer = refl

  sameOne : H.readAt 1 inValue ≡ H.readAt 2 explicitOne
  sameOne = refl

  shifted : H.readAt 1 inBody ≡ ready (Let (var 4) (var 3) (App (var 3) (App (var 3) (var 4))))
  shifted = refl

  atLevel : Nat → H.Fragment → Result L.Height
  atLevel fuel input = H.readAt 1 input FamilyConstructors.>>= L.underNat fuel

  two = ready (L.next (L.next L.bottom))

  byValue : atLevel 1 inValue ≡ two
  byValue = refl

  byBody : atLevel 1 inBody ≡ two
  byBody = refl

  byCall : atLevel 0 inCall ≡ two
  byCall = refl

  ignored : atLevel 1 wrongAnnotation ≡ invalid
  ignored = refl

  storage : (H.readAt 1 inValue FamilyConstructors.>>= λ e → L.check 1 e L.u L.u) ≡ invalid
  storage = refl

  validTele : L.levels (H.Tele.replay 0 tele) ≡ ready (L.next L.uniform ∷ L.uniform ∷ [])
  validTele = refl

  fixedPositions : teleZero ≡ H.Tele.source (App (var 2) (var 1)) (var 4) (H.Tele.plain (var 3))
  fixedPositions = refl

  oneParameter : H.Tele.split 0 teleZero ≡ ready 1
  oneParameter = refl

  zeroCarrier : H.Tele.replay 0 teleZero ≡ L.check 0 atParameter L.z L.u
  zeroCarrier = refl

  escapedLength : H.Tele.replay 0 teleLen ≡ invalid
  escapedLength = refl

  varyingLevel : H.Tele.replay 0 teleLocal ≡ invalid
  varyingLevel = refl

  kEndsPrefix : H.Tele.split 0 teleTail ≡ ready 0
  kEndsPrefix = refl

  zeroEndsPrefix : H.Tele.split 0 teleReset ≡ ready 0
  zeroEndsPrefix = refl

  nextEndsPrefix : H.Tele.split 0 teleNext ≡ ready 0
  nextEndsPrefix = refl

  changedTail : H.Tele.replay 0 teleTail ≡ invalid
  changedTail = refl

  transparentTail : H.Tele.replay 1 teleReduce ≡ H.Tele.replay 0 tele
  transparentTail = refl

  tailNeedsStep : H.Tele.split 0 teleReduce ≡ FamilyConstructors.unfinished
  tailNeedsStep = refl

  usesA : H.Tele.replay 1 teleA ≡ H.Tele.replay 0 teleZero
  usesA = refl

  needsBindingStep : H.Tele.replay 0 teleA ≡ FamilyConstructors.unfinished
  needsBindingStep = refl

  reducedLevel : H.Tele.replay 1 teleLetA ≡ H.Tele.replay 0 teleZero
  reducedLevel = refl

  lengthUnderA : H.Tele.split 1 teleReturnLen ≡ ready 0
  lengthUnderA = refl

  usesLargeA : L.levels (H.Tele.replay 1 teleLargeA) ≡
               ready (L.next (L.next L.uniform) ∷ L.next L.bottom ∷ [])
  usesLargeA = refl

  wrongUniverse : H.Tele.replay 1 teleMisreadA ≡ invalid
  wrongUniverse = refl

  openCarrier : H.Tele.replay 1 teleOpenA ≡ invalid
  openCarrier = refl

  writtenLevel : teleAlias ≡ H.Tele.source (App (var 2) (var 1)) (var 2)
                              (H.Tele.letAt (var 3) (var 0) (var 4))
  writtenLevel = refl

  levelAlias : H.Tele.replay 1 teleAlias ≡ H.Tele.replay 0 tele
  levelAlias = refl

  aliasNeedsStep : H.Tele.replay 0 teleAlias ≡ FamilyConstructors.unfinished
  aliasNeedsStep = refl

  useAlias : H.Tele.replay 2 teleAliasId ≡ H.Tele.replay 0 tele
  useAlias = refl

  ignoredBadId : H.Tele.replay 2 teleAliasBadId ≡ FamilyConstructors.unavailable
  ignoredBadId = refl

  sameFixed : H.Tele.replay 1 teleAliasFixed ≡ H.Tele.replay 1 teleA
  sameFixed = refl

  sameFixedBudget : H.Tele.replay 0 teleAliasFixed ≡ H.Tele.replay 0 teleA
  sameFixedBudget = refl

  sameSuccessor : L.levels (H.Tele.replay 1 teleAliasHigh) ≡
                  ready (L.next (L.next L.uniform) ∷ L.next L.uniform ∷ [])
  sameSuccessor = refl

  successorIsNotNat : H.Tele.replay 1 teleAliasBad ≡ invalid
  successorIsNotNat = refl

  anotherIndex : H.Tele.split 1 teleAliasLen ≡ ready 0
  anotherIndex = refl

  coincidesAtZero : H.Tele.replay 1 teleAliasZero ≡ H.Tele.replay 1 teleOpenA
  coincidesAtZero = refl

  noLift : H.Tele.replay 1 teleAliasNext ≡ invalid
  noLift = refl

  reducedAnnotation : H.Tele.replay 1 teleAliasLet ≡ H.Tele.replay 0 tele
  reducedAnnotation = refl

  aliasProduct : H.Tele.replay 2 teleEndo ≡ H.Tele.replay 0 tele
  aliasProduct = refl

  productFuel : H.Tele.replay 1 teleEndo ≡ FamilyConstructors.unfinished
  productFuel = refl

  changedParameter : H.Tele.split 2 teleEndoLen ≡ ready 0
  changedParameter = refl

  fixedConsumer : H.Tele.replay 2 teleEndoFixed ≡ H.Tele.replay 0 teleZero
  fixedConsumer = refl

  -- The binding Y : U 0 = X still depends on X even when Y is discarded.
  onlyAtZero : H.Tele.replay 2 teleEndoOpen ≡ FamilyConstructors.unavailable
  onlyAtZero = refl

  capturedValue : H.Tele.replay 1 teleCapture ≡ FamilyConstructors.unavailable
  capturedValue = refl

  fixedDomain : H.Tele.replay 1 teleFromNat ≡ H.Tele.replay 0 tele
  fixedDomain = refl

  fixedCodomain : H.Tele.replay 1 teleToNat ≡ H.Tele.replay 0 tele
  fixedCodomain = refl

  aboveZero : H.Tele.replay 1 teleToSort ≡ FamilyConstructors.unavailable
  aboveZero = refl

  fitsAboveZero : H.Tele.replay 1 teleRaised ≡ H.Tele.replay 1 teleAliasHigh
  fitsAboveZero = refl

  idAtAnyLevel : H.Tele.replay 1 teleId ≡ H.Tele.replay 0 tele
  idAtAnyLevel = refl

  idNeedsReduction : H.Tele.replay 0 teleId ≡ FamilyConstructors.unfinished
  idNeedsReduction = refl

  lengthUnderId : H.Tele.split 1 teleIdLen ≡ ready 0
  lengthUnderId = refl

  wrongIdDomain : H.Tele.replay 1 teleIdWrong ≡ invalid
  wrongIdDomain = refl

  typeAsLevel : H.Tele.replay 0 teleNotNat ≡ invalid
  typeAsLevel = refl

  higherField : H.Tele.replay 0 teleHigh ≡ invalid
  higherField = refl

  dropLength : H.Tele.replay 1 teleDrop ≡ H.Tele.replay 0 tele
  dropLength = refl

  needsStep : H.Tele.replay 0 teleDrop ≡ FamilyConstructors.unfinished
  needsStep = refl

  badArgument : H.Tele.replay 1 teleWrong ≡ invalid
  badArgument = refl

  fixedResult : H.Tele.replay 0 teleSmall ≡ invalid
  fixedResult = refl

  fresh : H.readAt 0 inValue ≡ invalid
  fresh = refl

  unresolved : H.readAt 3 inValue ≡ FamilyConstructors.unfinished
  unresolved = refl

  asApplied = λ i → App (var i) (var 2)
  twice = λ s z → App (asApplied s) (App (asApplied s) (asApplied z))

  inOrder : H.inFamily (local 1) H.numbers 1 inValue ≡ ready (twice 3 4)
  inOrder = refl

  exchanged : H.inFamily (local 2) H.reversed 1 inBody ≡ ready (twice 4 3)
  exchanged = refl

  recheck : H.inFamily (local 1) H.numbers 1 wrongAnnotation ≡ invalid
  recheck = refl

  keepsParameter : H.inFamily (local 1) H.numbers 0 (H.ordinary atParameter) ≡
                   ready (App (asApplied 3) (var 1))
  keepsParameter = refl

  keepsIndex : H.inFamily (local 1) H.numbers 0 (H.ordinary atIndex) ≡
               ready (App (asApplied 3) (var 0))
  keepsIndex = refl

  sameHeight : (H.inHeader (local 2) H.reversed inValue FamilyConstructors.>>= L.underNat 1) ≡ two
  sameHeight = refl
AGDA

# Keep the client fixed while the same body exports different usage contracts.
handle=$examples/handle-forward.sigmal
sed 's/= access h;/= access (access h);/' "$handle" > twice.sigmal
sed 's/= access h;/= access access;/' "$handle" > wrong.sigmal
printf '\nmodule HandleUnits where\n' >> SourceRun.agda
emit original "$examples/handle-access.sigmal"
emit wrapper "$handle"
sed 's/(access : H -> H)/(outer : H)/; s/= access h;/= outer;/' "$handle" > outer.sigmal
emit outside outer.sigmal
emit twice twice.sigmal
emit wrong wrong.sigmal
emit client "$examples/handle-client.sigmal"
sed 's/pass (forward h)/forward h/' "$examples/handle-client.sigmal" > action-client.sigmal
emit actionClient action-client.sigmal

cat >> SourceRun.agda <<'AGDA'

  import HandleTransfer as H
  module R = H.Reexport

  open import Agda.Builtin.Maybe using (Maybe; nothing)

  -- Check the entire unit, then expose the body under its explicit inputs.
  beneath : Nat → Term → Maybe Term
  beneath zero t = just t
  beneath (suc n) (Lam _ _ t) = beneath n t
  beneath _ _ = nothing

  exportedBody : Nat → Term → Reading → Maybe Term
  exportedBody n ty r with checkReadingAt 2 r ty | r
  ... | ready accepted | reading [] (Let _ t (var zero)) = beneath n t
  ... | _ | _ = nothing

  accessType = Pi (U 0) (Pi (var 0) (var 1))
  wrapperType = Pi (U 0) (Pi (Pi (var 0) (var 1)) (Pi (var 1) (var 2)))

  provider : R.Contract → Reading → H.Role
  provider c r with exportedBody 1 accessType r
  ... | just t = R.publish c (R.checkFunction c R.types [] (var 0) t)
  ... | nothing = H.other

  checkWrapper : R.Contract → H.Role → Reading → H.Result
  checkWrapper c dep r with exportedBody 2 wrapperType r
  ... | just t = R.checkFunction c R.imports (dep ∷ []) (var 1) t
  ... | nothing = H.checked H.unsupported

  forward : R.Contract → H.Role → Reading → H.Role
  forward c dep r = R.publish c (checkWrapper c dep r)

  owned = provider R.owned original
  shared = provider R.shared original

  moves : forward R.owned owned wrapper ≡ H.transferFn
  moves = refl

  lends : forward R.shared shared wrapper ≡ H.lendFn
  lends = refl

  -- Opening the two outer binders exposes exactly the rejected producer.
  outsideType = Pi (U 0) (Pi (var 0) (Pi (var 1) (var 2)))
  outsideBody : exportedBody 2 outsideType outside ≡ just R.otherView
  outsideBody = refl

  borrowed : checkWrapper R.owned shared wrapper ≡ H.checked (H.lent 0)
  borrowed = refl

  different : forward R.owned shared wrapper ≡ H.other
  different = refl

  two-calls : exportedBody 2 wrapperType twice ≡
              just (Lam (var 1) (var 2) (App (var 1) (App (var 1) (var 0))))
  two-calls = refl

  repeated : forward R.owned owned twice ≡ H.transferFn
  repeated = refl

  bad : checkReadingAt 2 wrong wrapperType ≡ ready rejected
  bad = refl

  clientType = Pi (U 0) (Pi (U 0) (Pi (Pi (var 0) (var 2)) (Pi (Pi (var 1) (var 2))
               (Pi (var 2) (Pi (Pi (var 3) (var 4)) (var 4))))))

  consume : H.Role → Reading → H.Result
  consume role r with exportedBody 6 clientType r
  ... | just t = R.clientWith role (var 4) t
  ... | nothing = H.checked H.unsupported

  accept : consume (forward R.owned owned wrapper) client ≡ H.checked H.transferred
  accept = refl

  refuse : consume (forward R.shared shared wrapper) client ≡ H.checked H.unavailable
  refuse = refl

  cannotPromiseView : forward R.shared owned wrapper ≡ H.other
  cannotPromiseView = refl

  returnsOwner : consume (forward R.owned owned wrapper) actionClient ≡ H.checked H.transferred
  returnsOwner = refl

  returnsView : consume (forward R.shared shared wrapper) actionClient ≡ H.checked (H.lent 1)
  returnsView = refl
AGDA
if [ -n "${SIGMALC-}" ]; then
    "$SIGMALC" prove < "$source_unit" > reduced.cbor
    printf '\nmodule Produced where\n  proof : Packages.Input\n  proof = ' >> SourceRun.agda
    ./proof-package --stdin --agda < reduced.cbor >> SourceRun.agda
    cat >> SourceRun.agda <<'AGDA'
  declarations : Packages.Input.families proof ≡
    decl sameHeader (keyed "Refl" (result sourceResult) ∷ []) ∷
    decl unaryHeader (keyed "Next" nextHeader ∷ keyed "Zero" zeroHeader ∷ []) ∷ []
  declarations = refl

  -- The five global slots are Same, Refl, Unary, Next, Zero.
  requested = atEndpoints (var 4) (var 2) (var 0)
  matches : Packages.check 3 proof (requested (var 0)) ≡ ready accepted
  matches = refl

  changed : Packages.check 3 proof (requested (App (var 1) (var 0))) ≡ ready rejected
  changed = refl
AGDA
fi
agda --no-libraries -Werror SourceRun.agda

rustc --edition=2021 -Dwarnings "$examples/read-levels.rs" -o read-levels
id_source=$examples/level-identity.sigmal
api_source=$examples/level-api.sigmal
client=$examples/level-client.sigmal

# The entry expression and the expected result come from different inputs.
check_level_source() {
    cat > LevelSource.agda <<'AGDA'
{-# OPTIONS --safe --without-K --no-cumulativity #-}
module LevelSource where

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
open import UniverseBounds using (asLevel; module ImportedIdentity)
open ImportedIdentity using (API; module Client; provider)

module Use (given : API) where
AGDA
    ./read-levels "$1" "$2" "$3" >> LevelSource.agda
    if test "$4" = three; then
        printf '  correct : returned ≡ 3\n  correct = refl\n' >> LevelSource.agda
    fi
    if agda --no-libraries -Werror LevelSource.agda > level.log 2>&1; then
        case $4 in three|prefix) return 0 ;; esac
    else
        case $4 in
            answer)
                name=$(sed -n 's/^  -- answer = //p' LevelSource.agda)
                line=$(grep -n "^  $name = " LevelSource.agda | cut -d: -f1)
                grep -F "LevelSource.agda:$line." level.log | grep -F '[UnequalTerms]' >/dev/null && return 0
                ;;
            level) grep -F '[UnequalSorts]' level.log >/dev/null && return 0 ;;
            value) grep -F '4 != 3' level.log >/dev/null && return 0 ;;
        esac
    fi
    cat level.log >&2
    printf 'Unexpected verdict for %s %s %s (%s)\n' "$@" >&2
    exit 1
}
check_level_source "$id_source" "$api_source" "$client" three
sed '/^answer :/,$d' "$client" > prefix.sigmal
printf 'number\n' >> prefix.sigmal
check_level_source "$id_source" --abstract prefix.sigmal prefix
check_level_source "$id_source" --abstract "$client" answer
sed 's/\.api\./api./g' prefix.sigmal > local-prefix.sigmal
sed 's/\.api\./api./g' "$client" > local-client.sigmal
check_level_source "$id_source" --parameter local-prefix.sigmal prefix
check_level_source "$id_source" --parameter local-client.sigmal answer
sed 's/0 Count/1 Count/' "$client" > mismatch.sigmal
check_level_source "$id_source" "$api_source" mismatch.sigmal level
sed 's/\.id 1 /.id 0 /' "$client" > lowered.sigmal
check_level_source "$id_source" "$api_source" lowered.sigmal level
sed 's/{ u }/{ 0 }/' "$id_source" > fixed.sigmal
check_level_source fixed.sigmal "$api_source" "$client" level
sed 's/Count 3/Count 4/' "$client" > four.sigmal
check_level_source "$id_source" "$api_source" four.sigmal value
sed 's/0 Count 3/(0e0) Count 30e-1/; s/: Selected = number;/: Selected = (3.0);/' "$client" > decimal.sigmal
check_level_source "$id_source" "$api_source" decimal.sigmal three
check_level_source "$id_source" --abstract decimal.sigmal answer
sed 's/: Selected = (3.0);/: $ { 0 } = (3.0);/' decimal.sigmal > decimal-type.sigmal

# Send the same resolved uses through the finite checker after specialization.
sed 's/^again answer$/number/' "$client" > annotated.sigmal
sed 's/0 Count/1 Count/; s/\.id 1 (/.id 0 (/; s/0 Selected/1 Selected/' "$client" > swapped.sigmal
sed 's/: Selected = number/: Selected = Count/' "$client" > wrong-value.sigmal
sed 's/: Selected = number/: $ { 0 } = number/' "$client" > wrong-type.sigmal
sed 's/^answer : Selected/answer/' annotated.sigmal > inferred.sigmal
sed 's/^answer : Selected/answer/' "$client" > inferred-call.sigmal
sed 's/^number$/Selected/' prefix.sigmal > wrong-result.sigmal
printf '%s\n' '&{ Nat = Count; } = .std.core.prelude;' '.api.id 0 Count 3' > direct.sigmal
printf '%s\n' '&{ Nat = Count; } = .std.core.prelude;' 'x : Count = .api.id 0 Count 3;' 'y = x;' y > after.sigmal
sed '/^number =/i\
Alias = Count;
s/0 Count 3/0 Alias 3/' "$client" > alias.sigmal
sed '/^again =/i\
_ = .api.id 0 Count number;\
_ = .api.id 0 Selected number;
' prefix.sigmal > discard.sigmal
sed '/0 Selected number/d' discard.sigmal > single-discard.sigmal
sed 's/0 Selected number/0 Count Selected/' discard.sigmal > bad-discard.sigmal
check_level_source "$id_source" --abstract inferred.sigmal prefix
check_level_source "$id_source" "$api_source" alias.sigmal three
sed '/^number =/i\
low : Count = 0e0; next = low; first = 1; high = first;
s/0 Count 3/next Count 3/; s/1 (\$ { 0 })/high ($ { next })/; s/0 Selected/low Selected/' "$client" > levels.sigmal
check_level_source "$id_source" "$api_source" levels.sigmal three
printf '%s\n' '&{ Nat = Count; } = .std.core.prelude;' 'Nat = 0;' '.api.id Nat Count Nat' > mixed.sigmal
sed 's/first = 1;/first = .api.id 0 Count 1;/' levels.sigmal > computed-level.sigmal
check_level_source "$id_source" "$api_source" computed-level.sigmal three
sed 's/1 (\$ { 0 })/1 ($ { .api.id 0 Count 0 })/' "$client" > computed-universe.sigmal
check_level_source "$id_source" "$api_source" computed-universe.sigmal three
sed '/^Selected =/i\
two : Count = 2; pick = .api.id two ($ { 1 }); Small = pick ($ { 0 });
s/1 (\$ { 0 }) Count/1 Small Count/' "$client" > level-two.sigmal
check_level_source "$id_source" "$api_source" level-two.sigmal three
for n in 1 3; do
    sed "s/two : Count = 2/two : Count = $n/" level-two.sigmal > "level-wrong-$n.sigmal"
    check_level_source "$id_source" "$api_source" "level-wrong-$n.sigmal" level
done
sed 's/two : Count/two : $ { 0 }/' level-two.sigmal > level-bad-type.sigmal
sed '/^number =/i\
_ = .api.id 255 ($ { 254 }) ($ { 253 });
' "$client" > level-discard.sigmal
check_level_source "$id_source" "$api_source" level-discard.sigmal three
sed '/^Selected =/i\
first = .api.id 0 Count 1; high = .api.id 0 Count first; Small : $ { high } = $ { 0 };
s/1 (\$ { 0 }) Count/1 Small Count/' prefix.sigmal > computed-type.sigmal
sed '/^number =/i\
_ = $ { .api.id 0 Count 1 };
' "$client" > computed-unused.sigmal
sed 's/two : Count = 2/two : Count = .api.id 0 Count 2/' level-two.sigmal > computed-two.sigmal
sed 's/id 255/id (.api.id 0 Count 255)/' level-discard.sigmal > computed-top.sigmal
for file in computed-type.sigmal computed-unused.sigmal computed-two.sigmal computed-top.sigmal; do
    check_level_source "$id_source" "$api_source" "$file" three
done
sed '/^again =/i\
k : Selected = 0;
s/0 Selected/k Selected/' prefix.sigmal > checked-level.sigmal
sed 's/k : Selected/k : $ { 0 }/' checked-level.sigmal > wrong-level.sigmal
check_level_source "$id_source" "$api_source" discard.sigmal three
cat > LevelReplay.agda <<'AGDA'
{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}
module LevelReplay where

open import FunctionTerms
open import FunctionConversion using (U; Both)
open import FunctionTyping using (Context; local; param; Assigns; underD; env; _⊢_∶_)
open import LocalDefinitions using (In)
open import FunctionBinders using (abstraction; bind; result)
open import FunctionSelectors using (unaryType; identityAt)
open import UniformFieldLevels using (normal; standard; transferResult)
open import FamilyConstructors using (Result; ready; invalid; unfinished; _>>=_)
open import SourceLets using (Body; inferred; written; return′; assign; module Using)
open Using 20 using (elaborate)
open import WellFounded using (_≤_)
import SourceBudget as B
import HeaderBindings as H
import ClosedSymbols as Symbols

open import NeutralConversion using (module FreshFamily)

-- The body w has type P e and must check at P k under the two new binders.
guard : Nat → Term → Nat → Term → Term
guard d e k t = Let (Pi family resultType)
  (Lam family resultType (Lam source target (var 0))) (ren suc t)
  where
  family = Pi (var (suc (suc d))) (U 0)
  source = App (var 0) (ren suc e)
  count = H.build (var (suc d)) (var d) k
  target = FreshFamily.atP count
  resultType = Pi source target

threeAt : Term → Term → Term
threeAt z s = App s (App s (App s z))

AGDA
finite_client() {
    ./read-levels --finite "${3:-$id_source}" "$api_source" "$2" ${4:+"$4"} > generated.term
    printf '\nmodule %s where\n' "$1" >> LevelReplay.agda
    sed 's/^/  /' generated.term >> LevelReplay.agda
}
finite_client Full "$client"
if [ "${1-}" = --wasm ]; then
    sh "$examples/check-freestanding-reader.sh" "$PWD/generated.term"
fi
finite_client Prefix prefix.sigmal
finite_client Annotated annotated.sigmal
finite_client Lowered lowered.sigmal
finite_client Swapped swapped.sigmal
finite_client WrongValue wrong-value.sigmal
finite_client WrongType wrong-type.sigmal
finite_client NoAnnotation inferred.sigmal
finite_client InferredCall inferred-call.sigmal
finite_client WrongResult wrong-result.sigmal
finite_client Direct direct.sigmal
finite_client After after.sigmal
finite_client Alias alias.sigmal
finite_client Levels levels.sigmal
finite_client ComputedLevel computed-level.sigmal "$id_source" 1
finite_client ComputedUniverse computed-universe.sigmal "$id_source" 0
finite_client WithType computed-type.sigmal "$id_source" 1
finite_client WrongCandidate computed-unused.sigmal "$id_source" 2
finite_client RightCandidate computed-unused.sigmal "$id_source" 1
finite_client ComputedTwo computed-two.sigmal "$id_source" 2
finite_client ComputedTop computed-top.sigmal "$id_source" 255
finite_client Higher level-two.sigmal
finite_client TooLow level-wrong-1.sigmal
finite_client TooHigh level-wrong-3.sigmal
finite_client WrongAlias level-bad-type.sigmal
finite_client Top level-discard.sigmal
finite_client BadTop level-discard.sigmal fixed.sigmal
finite_client Mixed mixed.sigmal
finite_client CheckedLevel checked-level.sigmal
finite_client WrongLevel wrong-level.sigmal
finite_client Discard discard.sigmal
finite_client SingleDiscard single-discard.sigmal
finite_client BadDiscard bad-discard.sigmal
finite_client Four four.sigmal
finite_client Decimal decimal.sigmal
finite_client DecimalType decimal-type.sigmal
finite_client Fixed "$client" fixed.sigmal
cat >> LevelReplay.agda <<'AGDA'

open Full

specialized : ∀ u → producer u ≡ identityAt u
specialized u = refl

module Instance where
  open import FunctionTyping
  open import FunctionSelectors using (identityTyped; identityCall)
  open import FunctionConversion using (equal)
  open import LocalDefinitions using (raw; trans)

  same-source : Higher.producer ≡ producer
  same-source = refl

  same-top : Top.producer ≡ producer
  same-top = refl

  inlineAt : Nat → Term
  inlineAt u = Let (unaryType u) (producer u) (var 0)

  instance-typed : ∀ {Γ} u → Γ ⊢ inlineAt u ∶ unaryType u
  instance-typed u = let′ {B = unaryType u}
    (product (universe′ u) (product (variable′ hereP) (variable′ (skipP hereP))))
    (identityTyped u) (variable′ hereD)

  returns : ∀ {ρ} u A x → In ρ (App (App (inlineAt u) A) x) x
  returns u A x = trans (appEq (appEq (asEquation letR) (raw equal)) (raw equal))
                        (identityCall u A x)

visible = local standard (unaryType 0) (producer 0)
assumed = param standard (unaryType 0)
both = local visible (unaryType 1) (producer 1)
only-large = local assumed (unaryType 1) (producer 1)
only-small = param visible (unaryType 1)
neither = param assumed (unaryType 1)

run : Context → Body → Result Term
run Γ b = B.evaluate 20 Γ (var 4) b
three = threeAt (var 3) (var 2)
call = App (App (var 1) (var 4))

value : run both client ≡ ready three
value = refl

opaque-value : run only-large client ≡ ready (call (call three))
opaque-value = refl

opaque-type : run only-small client ≡ invalid
opaque-type = refl

no-bodies : run neither client ≡ invalid
no-bodies = refl

-- Pin the scopes of the three inferred locals and the checked annotation.
expected : Term → Term
expected t =
  Let (var 4) (call three)
    (Let (U 0) (App (App (var 1) (U 0)) (var 5))
      (Let (Pi (var 0) (var 1)) (App (var 3) (var 0)) t))

bind-answer = Let (var 1) (var 2)

checkedClient = expected (bind-answer (App (var 1) (var 0)))

same-client : elaborate both client ≡ ready checkedClient
same-client = refl

same-prefix : elaborate neither Prefix.client ≡ ready (expected (var 2))
same-prefix = refl

prefix-visible : elaborate both Prefix.client ≡ ready (expected (var 2))
prefix-visible = refl

prefix-small : elaborate only-small Prefix.client ≡ ready (expected (var 2))
prefix-small = refl

prefix-large : elaborate only-large Prefix.client ≡ ready (expected (var 2))
prefix-large = refl

same-annotation : elaborate both Annotated.client ≡ ready (expected (bind-answer (var 3)))
same-annotation = refl

-- Returning number makes the result type independent of Selected.
applications : run neither Prefix.client ≡ ready (call three)
applications = refl

annotation : run neither Annotated.client ≡ invalid
annotation = refl

needs-large : run only-small Annotated.client ≡ invalid
needs-large = refl

enough : run only-large Annotated.client ≡ ready (call three)
enough = refl

-- Removing the requested type removes the need to unfold Selected.
inferred-answer : run neither NoAnnotation.client ≡ ready (call three)
inferred-answer = refl

-- The last call still needs the conversion, even after inferring answer.
inferred-call : elaborate neither InferredCall.client ≡
  ready (expected (Let (var 7) (var 2) (App (var 1) (var 0))))
inferred-call = refl

call-needs-conversion : run neither InferredCall.client ≡ invalid
call-needs-conversion = refl

direct : run both Direct.client ≡ ready three
direct = refl

after-annotation : run both After.client ≡ ready three
after-annotation = refl

good-bindings : elaborate both WrongResult.client ≡ ready (expected (var 1))
good-bindings = refl

wrong-result : run both WrongResult.client ≡ invalid
wrong-result = refl

alias-before-import : run both Alias.client ≡ ready three
alias-before-import = refl

level-aliases : run both Levels.client ≡ ready three
level-aliases = refl

aliases-visible : run only-large Levels.client ≡ ready (call (call three))
aliases-visible = refl

aliases-opaque : run only-small Levels.client ≡ invalid
aliases-opaque = refl

computed-level : run both ComputedLevel.client ≡ ready three
computed-level = refl

hidden-level : elaborate only-large ComputedLevel.client ≡ invalid
hidden-level = refl

computed-universe : run both ComputedUniverse.client ≡ ready three
computed-universe = refl

hidden-universe : elaborate only-large ComputedUniverse.client ≡ invalid
hidden-universe = refl

checked-type : run only-small WithType.client ≡ ready three
checked-type = refl

wrong-proposal : elaborate both WrongCandidate.client ≡ invalid
wrong-proposal = refl

right-proposal : run both RightCandidate.client ≡ ready three
right-proposal = refl

at-two : run both ComputedTwo.client ≡ ready three
at-two = refl

at-top : run both ComputedTop.client ≡ ready three
at-top = refl

probe : Term → Nat → Body
probe e k = inferred (guard 2 e k (U k)) (return′ (var 0))

wrong-guess : elaborate both (probe (call three) 0) ≡ invalid
wrong-guess = refl

wrong-carrier : elaborate both (probe (U 0) 0) ≡ invalid
wrong-carrier = refl

no-steps : Using.elaborate 0 both (probe (call three) 3) ≡ unfinished
no-steps = refl

higher-level : run both Higher.client ≡ ready three
higher-level = refl

higher-needs-large : run only-small Higher.client ≡ invalid
higher-needs-large = refl

too-low : run both TooLow.client ≡ invalid
too-low = refl

bad-level-type : run both WrongAlias.client ≡ invalid
bad-level-type = refl

too-high : run both TooHigh.client ≡ invalid
too-high = refl

independent : B.evaluate 20 neither (U 1)
  (return′ (App (App (Instance.inlineAt 2) (U 1)) (U 0))) ≡ ready (U 0)
independent = refl

discarded-universe : run both Top.client ≡ ready three
discarded-universe = refl

discarded-producer : elaborate both BadTop.client ≡ invalid
discarded-producer = refl

level-and-value : elaborate both Mixed.client ≡
  ready (Let (var 4) (var 3) (App (App (var 2) (var 5)) (var 0)))
level-and-value = refl

checked-level : run both CheckedLevel.client ≡ ready three
checked-level = refl

checked-level-visible : run only-large CheckedLevel.client ≡ ready (call three)
checked-level-visible = refl

checked-level-hidden : elaborate neither CheckedLevel.client ≡ invalid
checked-level-hidden = refl

level-needs-body : elaborate only-small CheckedLevel.client ≡ invalid
level-needs-body = refl

level-needs-time : Using.elaborate 0 both CheckedLevel.client ≡ unfinished
level-needs-time = refl

bad-local : elaborate both WrongLevel.client ≡ invalid
bad-local = refl

discard-both : run both Discard.client ≡ ready three
discard-both = refl

single-discard : run neither SingleDiscard.client ≡ ready (call three)
single-discard = refl

discard-stuck : run neither Discard.client ≡ invalid
discard-stuck = refl

discard-invalid : run both BadDiscard.client ≡ invalid
discard-invalid = refl

-- Exercise all three points at which this client can finish.
-- FAILED(2026-12-14): Composing proofs of closed evaluations -> Agda exhausted its heap. Now: Check the result directly here and in imported.
larger : ∀ k → 20 ≤ k → B.evaluate k both (var 4) client ≡ ready three
larger k le = B.preserve 20 k le both (var 4) client (λ ())

bad-result : ∀ k → 20 ≤ k → B.evaluate k both (var 4) WrongResult.client ≡ invalid
bad-result k le = B.preserve 20 k le both (var 4) WrongResult.client (λ ())

bad-binding : ∀ k → 20 ≤ k → B.evaluate k both (var 4) BadDiscard.client ≡ invalid
bad-binding k le = B.preserve 20 k le both (var 4) BadDiscard.client (λ ())

prefix-without-reduction : Using.elaborate 0 both Prefix.client ≡ ready (expected (var 2))
prefix-without-reduction = refl

needs-conversion : Using.elaborate 0 both Annotated.client ≡ unfinished
needs-conversion = refl

wrong-level : run both Lowered.client ≡ invalid
wrong-level = refl

swapped : run both Swapped.client ≡ invalid
swapped = refl

wrong-value : run both WrongValue.client ≡ invalid
wrong-value = refl

wrong-annotation : run both WrongType.client ≡ invalid
wrong-annotation = refl

decimal : run both Decimal.client ≡ ready three
decimal = refl

decimal-opaque : elaborate only-small Decimal.client ≡ invalid
decimal-opaque = refl

decimal-visible : run only-large Decimal.client ≡ ready (call three)
decimal-visible = refl

decimal-type : elaborate both DecimalType.client ≡ invalid
decimal-type = refl

changed : run both Four.client ≡ ready (App (var 2) three)
changed = refl

fixed-level : run (local visible (unaryType 1) (Fixed.producer 1)) client ≡ invalid
fixed-level = refl

-- Replace the abstract Nat signature under the two local specializations.
open H.Bindings
linked : Context → Context
linked Γ = local (local Γ (unaryType 0) (producer 0)) (unaryType 1) (producer 1)

transfer : ∀ b → Assigns both (linked (Δ b)) (move b)
transfer b = underD (unaryType 1) (producer 1) (underD (unaryType 0) (producer 0) (fits b))

-- Keep the client abstract while Agda checks the evidence for substitution.
Transferred : H.Bindings → Term → Term → Set
Transferred b t v = Both (linked (Δ b) ⊢ sub (move b) t ∶ move b 4)
                         (In (env (linked (Δ b))) (sub (move b) t) (sub (move b) v))

transport : ∀ b t v → normal 20 both (var 4) t ≡ ready v → Transferred b t v
transport b t v = transferResult 20 both (var 4) t {v} (transfer b)

imported : ∀ b → Transferred b checkedClient three
imported b = transport b checkedClient three refl

-- In the imported context the brand occupies slot 2 after adding f and g.
atBrand : Nat → Term
atBrand i = App (var i) (var 2)

fromImport : Result H.Bindings → Body → Result Term
fromImport resolved t = resolved >>= λ b →
  B.evaluate 20 (linked (Δ b)) (atBrand 5) (assign (move b) t)

original = H.resolve (Symbols.local 1) H.numbers
reordered = H.resolve (Symbols.local 2) H.reversed

ordinary-order : fromImport original client ≡ ready (threeAt (atBrand 4) (atBrand 3))
ordinary-order = refl

other-order : fromImport reordered client ≡ ready (threeAt (atBrand 3) (atBrand 4))
other-order = refl

mapped-level : fromImport reordered ComputedLevel.client ≡ ready (threeAt (atBrand 3) (atBrand 4))
mapped-level = refl

mapped-universe : fromImport original ComputedUniverse.client ≡ ready (threeAt (atBrand 4) (atBrand 3))
mapped-universe = refl

fresh carried : Result H.Bindings → Result Term
fresh resolved = resolved >>= λ b → elaborate (linked (Δ b)) (assign (move b) client)
carried resolved = resolved >>= λ b → ready (sub (move b) checkedClient)

retranslated : fresh reordered ≡ carried reordered
retranslated = refl

same-order : fresh original ≡ carried original
same-order = refl

bad-client : fromImport reordered WrongValue.client ≡ invalid
bad-client = refl

-- A malformed core input can also bypass source elaboration and reach replay directly.
bad-core : (reordered >>= λ b → normal 20 (linked (Δ b)) (atBrand 5)
            (sub (move b) (expected (Let (var 1) (var 7) (App (var 1) (var 0)))))) ≡ invalid
bad-core = refl
AGDA
agda --no-libraries -Werror LevelReplay.agda

# These controls add an open level and a request as inputs to the resolved model.
level_call() {
    cat > LevelCall.agda <<AGDA
{-# OPTIONS --safe --without-K --no-cumulativity #-}
module LevelCall where
open import Agda.Builtin.Nat using (Nat)
open import UniverseBounds using (module ImportedIdentity)
open ImportedIdentity using (API; module Client; provider)
open import EmptyAnswer using (Free)
open import FreeSequencing using (module Counter)
module Use (n : Nat) (request : Free Counter.Op Nat) where
  open Client provider
  answer : selected
  answer = API.id provider $1 Nat number
AGDA
    if agda --no-libraries -Werror LevelCall.agda > result.log 2>&1; then
        test "$2" = accepted && return 0
    elif grep -F "error: [$2]" result.log >/dev/null; then
        return 0
    fi
    printf 'Expected %s for level %s\n' "$2" "$1" >&2
    cat result.log >&2
    exit 1
}
level_call 0 accepted
level_call 1 UnequalSorts
level_call n UnequalSorts
level_call request UnequalTerms
