{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ByteListInputs where

open import Agda.Builtin.Maybe using (just)
open import Agda.Builtin.Sigma using (fst; snd)
open import FunctionTerms
open import FunctionTyping using (Context; _⊢_∶_; variable′; apply′; substitute)
open import FunctionChecking using (lookup)
open import FunctionNormalization using (outcome; accepted; module WithBudget)
open import LocalDefinitions using (dropRaised)
open import FamilyConstructors using (mapList)
open import InterfaceSubstitution using (images)
open import OptionWire using (Fin; first; next)
open import ResolvedKeyConversion using (up; module Read)
open import ClosedSymbols using (bytes)
import KeyPayloadTyping as K
import FinEncoding as F
import OctetKeys as O
import SequenceKeys as S
open import ByteArguments as B using (module N; finBrand; fin; found; witness)
import ByteListTyping as T
import ByteSequence as L

-- Both constructors return Fin (S n). Only Next takes a position at n.
after = App (App (var 5) (var 1)) (App (up 2 (O.σ 7)) (var 0))

firstType = Pi (var 15) (Pi (var 7) after)
nextType = Pi (var 15) (Pi (var 7) (Pi (App (App (var 5) (var 1)) (var 0)) (ren suc after)))

firstSlot : found (lookup O.client 2) ≡ just firstType
firstSlot = refl
nextSlot : found (lookup O.client 1) ≡ just nextType
nextSlot = refl

start : ∀ n → O.client ⊢ App (App (O.σ 2) (O.σ 9)) (N.numeral n) ∶ fin (suc n)
start n = apply′ (apply′ (variable′ (witness (lookup O.client 2) firstSlot)) finBrand) (N.number n)
step : ∀ n → O.client ⊢ App (App (O.σ 1) (O.σ 9)) (N.numeral n) ∶ Pi (fin n) (ren suc (fin (suc n)))
step n = apply′ (apply′ (variable′ (witness (lookup O.client 1) nextSlot)) finBrand) (N.number n)

module Positions (Γ : Context) (δ : Sub) (z : Term) (A : Nat → Term)
    (initial : ∀ n → Γ ⊢ App (App (δ 2) (δ 9)) (F.Calculation.numeral δ z n) ∶ A (suc n))
    (advance : ∀ n → Γ ⊢ App (App (δ 1) (δ 9)) (F.Calculation.numeral δ z n) ∶ Pi (A n) (ren suc (A (suc n)))) where
  typed : ∀ {n} (i : Fin n) → Γ ⊢ F.Calculation.position δ z i ∶ A n
  typed (first {k}) = initial k
  typed (next {k} i) with apply′ (advance k) (typed i)
  ... | p rewrite dropRaised (F.Calculation.position δ z i) (A (suc k)) = p

module Check = Positions O.client O.σ O.zeroNat fin start step

-- The two list producers use the same List declaration and its two uniform arguments.
src = T.Signature.context (fst T.declarations)
list = ren suc S.source
empty = ren suc S.emptyInput
put = App (App (var 1) (var 11)) (var 10)
putType = Pi (var 10) (Pi (up 1 list) (up 2 list))

checkedNil : outcome (WithBudget.replay 6 src list empty) ≡ accepted
checkedNil = refl
checkedCons : outcome (WithBudget.replay 6 src putType put) ≡ accepted
checkedCons = refl

module Build (width : Nat) (Δ : Context) (σ : Sub)
   (base : Δ ⊢ sub σ empty ∶ sub σ list)
   (cons : Δ ⊢ sub σ put ∶ sub σ putType)
   (pos : Fin width → Term) (each : ∀ i → Δ ⊢ pos i ∶ σ 10) where
  A = sub σ list
  prepend : ∀ i → Δ ⊢ App (sub σ put) (pos i) ∶ Pi A (ren suc A)
  prepend i with apply′ cons (each i)
  ... | p rewrite dropRaised (pos i) A | K.under (pos i) A = p
  pieces : ∀ xs → Δ ⊢ S.Calculation.sourceList σ (mapList pos xs) ∶ A
  pieces [] = base
  pieces (i ∷ is) = K.call A (prepend i) (pieces is)

  run : Δ ⊢ sub σ S.adapter ∶ sub σ S.claim → ∀ xs →
        Δ ⊢ App (sub σ S.adapter) (S.Calculation.sourceList σ (mapList pos xs)) ∶ σ 12
  run fn xs = K.call (σ 12) fn (pieces xs)

nilProof : src ⊢ empty ∶ list
nilProof = O.term (WithBudget.replay 6 src list empty) checkedNil
consProof : src ⊢ put ∶ putType
consProof = O.term (WithBudget.replay 6 src putType put) checkedCons

-- Keep the bound abstract while checking the arguments. Only the last
-- application specializes the position and the list together at 256.
module At (width : Nat) where
  module A = T.Use (fst T.declarations) (snd T.declarations) B.Γ
    (images (B.Instance.args width)) (B.Instance.typedInputs width)
  emptyList : A.dst ⊢ sub A.σ₄ empty ∶ sub A.σ₄ list
  emptyList = substitute A.loaded nilProof
  nonempty : A.dst ⊢ sub A.σ₄ put ∶ sub A.σ₄ putType
  nonempty = substitute A.loaded consProof

  pos : Fin width → Term
  pos i = up 5 (F.Calculation.position O.σ O.zeroNat i)
  each : ∀ i → A.dst ⊢ pos i ∶ A.σ₄ 10
  each i = B.raise 5 A.dst {O.client} refl (Check.typed i)
  module Public = Build width A.dst A.σ₄ emptyList nonempty pos each

module Bytes = At 256

-- These are the start and end terms of ByteSequence.Proof.agrees.

application : ∀ xs → T.Applied.dst ⊢
  App (sub L.Proof.σ S.adapter) (S.Calculation.sourceList L.Proof.σ (L.Proof.positions xs)) ∶ up 25 K.key
application xs = Bytes.Public.run T.Applied.typed xs

reader : ∀ xs → T.Applied.dst ⊢ Read.term 25 (bytes xs) ∶ up 25 K.key
reader xs = B.raise 25 T.Applied.dst {K.Γ} refl (K.byteKey (K.Literals.byteTrees xs))
