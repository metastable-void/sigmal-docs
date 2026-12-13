{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module KeyPayloads where

open import FunctionTerms using (Nat; zero; suc; Term; var; App; _∷_; []; _≡_; refl)
open import FunctionConversion using (U; Empty)
open import FunctionTyping using (Context; param)
open import FunctionBinders using (Header; bind; result)
open import FunctionNormalization using (Outcome; outcome; accepted; rejected; module WithBudget)
open import FamilyComparison using (module Declarations)
open import RecordFieldComparison using (Attempt; andThen; done)
open import Agda.Builtin.Nat using (_+_; _*_)
open import Agda.Builtin.Unit using (tt)
open import JointLevelComparison using (left; right)
open import FiniteSums using (Layout; single; plus; bits; lower; upper; model; module Block)
import FiniteSums as D
open Block using (Tree; rank)
open import SequenceLiterals using (scalar; yes)
open import ClosedSymbols using (Key; text)
open import FirstLabels using (module Initial)
open import ScalarRanges using (module Points)
open import SiteParameters using (module Carrier)
import FamilyConstructors as F

open Declarations (Key Empty)
open Using (λ a b → Initial.K.answer (Initial.K.equal a b))

singleton = coreDecl (result (U 0)) 0
  (keyed (text (scalar 79 yes ∷ [])) (result (var 0)) ∷ [])

double = coreDecl (bind (U 0) (result (U 0))) 1
  (keyed (text (scalar 48 yes ∷ [])) side ∷ keyed (text (scalar 49 yes ∷ [])) side ∷ [])
  where
    side = bind (var 0) (result (App (var 2) (var 1)))

sum = coreDecl (bind (U 0) (bind (U 0) (result (U 0)))) 2
  (keyed (text (scalar 76 yes ∷ [])) (side 1) ∷
   keyed (text (scalar 82 yes ∷ [])) (side 0) ∷ [])
  where
    side : Nat → Header
    side i = bind (var i) (result (App (App (var 3) (var 2)) (var 1)))

list = coreDecl (bind (U 0) (result (U 0))) 1
  (keyed (text (scalar 69 yes ∷ [])) (result (App (var 1) (var 0))) ∷
   keyed (text (scalar 67 yes ∷ []))
    (bind (var 0) (bind (App (var 2) (var 1)) (result (App (var 3) (var 2))))) ∷ [])

build : Attempt (F.Result Context)
build = andThen Carrier.build λ prefix →
  done (F._>>=_ prefix λ Γ → contextAfter 0 Γ (singleton ∷ double ∷ sum ∷ list ∷ []))

-- X, Cons, Nil, List, R, L, Sum, high, low, Double, Only, One, L, B, N, T, Key, C, E, Sequence, S, Z, Count.
extend : Context → Context
extend Γ = param Γ (U 0)

carrier : Layout → Term
carrier single = var 11
carrier (D.double a) = App (var 9) (carrier a)
carrier (plus a b) = App (App (var 6) (carrier a)) (carrier b)

value : ∀ a → Tree (model a) → Term
value single tt = var 10
value (D.double a) (left x) = App (App (var 8) (carrier a)) (value a x)
value (D.double a) (right x) = App (App (var 7) (carrier a)) (value a x)
value (plus a b) (left x) = App (App (App (var 5) (carrier a)) (carrier b)) (value a x)
value (plus a b) (right x) = App (App (App (var 4) (carrier a)) (carrier b)) (value b x)

-- Count alternatives directly on the emitted type in this context.
count : Term → Nat
count (var 11) = 1
count (App (var 9) a) = 2 * count a
count (App (App (var 6) a) b) = count a + count b
count _ = 0

firstRange : count (carrier lower) ≡ 0xD800
firstRange = refl

secondRange : count (carrier upper) ≡ 0x102000
secondRange = refl

byteCount : count (carrier D.octet) ≡ 256
byteCount = refl

point = carrier (plus lower upper)
octet = carrier D.octet
seq = App (var 3)
instanceAt : Nat → Term
instanceAt i = App (App (App (var i) (seq point)) (seq octet)) (var 0)

check : Term → Attempt (F.Result Outcome)
check body = andThen build λ r → done (F._>>=_ r λ Γ →
  F.ready (outcome (WithBudget.replay 0 (extend Γ) (instanceAt 16) body)))

nil = App (var 2)
cons : Term → Term → Term → Term
cons A x = App (App (App (var 1) A) x)

one : Term → Term → Term
one A x = cons A x (nil A)

asText = App (instanceAt 15)
asBytes = App (instanceAt 13)

zeros ones : ∀ n → Tree (model (bits n))
zeros zero = tt
zeros (suc n) = left (zeros n)
ones zero = tt
ones (suc n) = right (ones n)

lowBit : ∀ n → Tree (model (bits (suc n)))
lowBit zero = right tt
lowBit (suc n) = left (lowBit n)

byteOne : rank (model D.octet) (lowBit 7) ≡ 1
byteOne = refl

byteHigh : rank (model D.octet) (right (zeros 7)) ≡ 128
byteHigh = refl

-- The leftmost bit is most significant within each interval.
beforeGap : Points.code (left (right (right (right (ones 11))))) ≡ 0xD7FF
beforeGap = refl

afterGap : Points.code (right (left (zeros 13))) ≡ 0xE000
afterGap = refl

bmpEnd : Points.code (right (left (ones 13))) ≡ 0xFFFF
bmpEnd = refl

nextPlane : Points.code (right (right (zeros 20))) ≡ 0x10000
nextPlane = refl

lowInSupplement : Points.code (right (right (lowBit 19))) ≡ 0x10001
lowInSupplement = refl

highInSupplement : Points.code (right (right (right (zeros 19)))) ≡ 0x90000
highInSupplement = refl

lastPoint : Points.code (right (right (ones 20))) ≡ 0x10FFFF
lastPoint = refl

-- At 128 the outer constructor must be the one keyed by the digit 1.
outerBit : value D.octet (right (zeros 7)) ≡
           App (App (var 7) (carrier (bits 7))) (value (bits 7) (zeros 7))
outerBit = refl

emptyText : check (asText (nil point)) ≡ done (F.ready accepted)
emptyText = refl

emptyBytes : check (asBytes (nil octet)) ≡ done (F.ready accepted)
emptyBytes = refl

wrongEmpty : check (asBytes (nil point)) ≡ done (F.ready rejected)
wrongEmpty = refl

maximum = value (plus lower upper) (right (right (ones 20)))

initial : check (asText (one point (value (plus lower upper) (left (left (zeros 15)))))) ≡
          done (F.ready accepted)
initial = refl

top : check (asText (one point maximum)) ≡ done (F.ready accepted)
top = refl

lastByte : check (asBytes (one octet (value D.octet (ones 8)))) ≡ done (F.ready accepted)
lastByte = refl

tooShort : check (asBytes (one octet (value (bits 7) (zeros 7)))) ≡ done (F.ready rejected)
tooShort = refl

tooWide : check (asBytes (one octet (value (bits 9) (zeros 9)))) ≡ done (F.ready rejected)
tooWide = refl

rawZero : check (asBytes (one octet (var 21))) ≡ done (F.ready rejected)
rawZero = refl
