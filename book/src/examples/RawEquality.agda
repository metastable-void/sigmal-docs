{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

open import Agda.Builtin.Bool using (Bool; true; false)
module RawEquality (records : Bool) where

open import RawTerms records
open import RawConversion records using (Both; both; Empty)
import RawTerms as T

data Judgment (E P : Set) : Set where
  yes : P → Judgment E P
  no : (P → Empty) → Judgment E P
  incomplete : E → Judgment E P

module Answers where
  data Settled {E P : Set} : Judgment E P → Set where
    proved : ∀ {p} → Settled (yes p)
    refuted : ∀ {absent} → Settled (no absent)

Decide : Set → Set
Decide = Judgment Empty

-- Structural equality includes the annotations. Binders already use de Bruijn indices.
natEq : (i j : Nat) → Decide (i ≡ j)
natEq zero zero = yes refl
natEq zero (suc j) = no (λ ())
natEq (suc i) zero = no (λ ())
natEq (suc i) (suc j) with natEq i j
... | yes same = yes (cong suc same)
... | no diff = no (λ { refl → diff refl })

private
  keysEq : (js ks : List Nat) → Decide (js ≡ ks)
  keysEq [] [] = yes refl
  keysEq [] (_ ∷ _) = no (λ ())
  keysEq (_ ∷ _) [] = no (λ ())
  keysEq (j ∷ js) (k ∷ ks) with natEq j k | keysEq js ks
  ... | no n | _ = no (λ { refl → n refl })
  ... | yes _ | no n = no (λ { refl → n refl })
  ... | yes refl | yes refl = yes refl

  tag : Form → List Nat
  tag (universe i) = 0 ∷ i ∷ []
  tag (constant i) = 1 ∷ i ∷ []
  tag pi = 2 ∷ []
  tag lam = 3 ∷ []
  tag app = 4 ∷ []
  tag def = 5 ∷ []
  tag (literal _ ks) = 6 ∷ ks
  tag (project _ k) = 7 ∷ k ∷ []
  tag (rowEnd _) = 8 ∷ []
  tag (rowField _ k) = 9 ∷ k ∷ []

  decode : (b : Bool) → List Nat → T.Form b
  decode b (0 ∷ i ∷ []) = T.universe i
  decode b (1 ∷ i ∷ []) = T.constant i
  decode b (2 ∷ []) = T.pi
  decode b (3 ∷ []) = T.lam
  decode b (4 ∷ []) = T.app
  decode b (5 ∷ []) = T.def
  decode true (6 ∷ ks) = T.literal T.on ks
  decode true (7 ∷ k ∷ []) = T.project T.on k
  decode true (8 ∷ []) = T.rowEnd T.on
  decode true (9 ∷ k ∷ []) = T.rowField T.on k
  decode b _ = T.def

  returns : ∀ f → decode records (tag f) ≡ f
  returns (universe _) = refl
  returns (constant _) = refl
  returns pi = refl
  returns lam = refl
  returns app = refl
  returns def = refl
  returns (literal on _) = refl
  returns (project on _) = refl
  returns (rowEnd on) = refl
  returns (rowField on _) = refl

formEq : ∀ f g → Decide (f ≡ g)
formEq f g with keysEq (tag f) (tag g)
... | no n = no (λ e → n (cong tag e))
... | yes p = yes (sym (returns f) ∙ (cong (decode records) p ∙ returns g))

asList : ∀ {ds} → Fields ds → List Term
asList end = []
asList (t ▹ ts) = t ∷ asList ts

children : Term → List Term
children (var _) = []
children (node _ ts) = asList ts

listInjective : ∀ {ds} (ts us : Fields ds) → asList ts ≡ asList us → ts ≡ us
listInjective end end refl = refl
listInjective (t ▹ ts) (u ▹ us) p with split p
  where
    split : ∀ {x y : Term} {xs ys} → x ∷ xs ≡ y ∷ ys → Both (x ≡ y) (xs ≡ ys)
    split refl = both refl refl
... | both h tl = cong₂ _▹_ h (listInjective ts us tl)

fieldHead : ∀ {d ds} → Fields (d ∷ ds) → Term
fieldHead (t ▹ _) = t

fieldTail : ∀ {d ds} → Fields (d ∷ ds) → Fields ds
fieldTail (_ ▹ ts) = ts

mutual
  termEq : ∀ t u → Decide (t ≡ u)
  termEq (var i) (var j) with natEq i j
  ... | yes eq = yes (cong var eq)
  ... | no diff = no (λ { refl → diff refl })
  termEq (var _) (node _ _) = no (λ ())
  termEq (node _ _) (var _) = no (λ ())
  termEq (node f ts) (node g us) with formEq f g
  ... | no diff = no (λ { refl → diff refl })
  ... | yes refl with fieldsEq ts us
  ...   | yes eq = yes (cong (node f) eq)
  ...   | no diff = no (λ e → diff (listInjective ts us (cong children e)))

  fieldsEq : ∀ {ds} (ts us : Fields ds) → Decide (ts ≡ us)
  fieldsEq end end = yes refl
  fieldsEq (t ▹ ts) (u ▹ us) with termEq t u | fieldsEq ts us
  ... | no diff | _ = no (λ e → diff (cong fieldHead e))
  ... | yes _ | no diff = no (λ e → diff (cong fieldTail e))
  ... | yes h | yes tl = yes (cong₂ _▹_ h tl)
