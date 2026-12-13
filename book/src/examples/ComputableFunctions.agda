{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ComputableFunctions where

open import Agda.Primitive using (Setω)
open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (_,_)
open import Agda.Builtin.Nat using (_+_)
open import Agda.Builtin.Maybe using (just)
open import RawTerms true
open import RawConversion true using (U; both; equal)
open import RawExchange true using (Converts; backwards; follows; reduces; products; levels; meet-up-to-order; via)
open import RawDefinitions true using (substAll)
open import LocalUnfolding using (plusZero; plusSuccessor)
open import WellFounded using (_≤_)
open import LevelModel using (max)
open import ReplayBudget using (leftBound; rightBound; padding)
open import RecordHeads using (shape; fixed; untouched; arrow; sort)
open import RecordAccessibility using (SN; passive; beforeSub; _and_; noneLeft)
open import RecordCandidates
open Dependent using (module Function; introduce)
open import ComputableTypes
open import CandidateUniverses
open Interpreted

-- Has is a normalization property. It does not infer a source type
-- or demand normalization of an arbitrary claimed type before conversion.
data Has (t T : Term) : Setω where
  at : ∀ {n k A D} → Converts T A → View (S n) k A D → Holds D t → Has t T

retag : ∀ {t A B} → Converts A B → Has t A → Has t B
retag eq (at p a x) = at (follows (backwards eq) p) a x

normal : ∀ {t A} → Has t A → SN t
normal (at {D = D} _ _ x) = terminates D x

given : ∀ {n A D t} → Meaning (S n) A D → Holds D t → Has t A
given (form _ p a) x = at p a x

member : ∀ {n A D t} → Meaning (S n) A D → Has t A → Holds D t
member {n} (form _ p a) (at {m} q b x) =
  to (Comparison.compare (agree m n) (same b a eq) b a eq) x
  where eq = follows (backwards q) p

expose : ∀ {i k t A l D} {W : Sorts i} → shape t ≡ just l → Converts t A → View W k A D → just l ≡ k
expose h eq v with meet-up-to-order eq
... | via a p b = sym (fixed h a) ∙ (untouched p ∙ stable v b)

atSort : ∀ {i A} → Has A (U i) → Interpreted (S i) A
atSort {i} (at {m} p a x) with expose refl p a
... | refl with a
...   | sortAt d with levels p
...     | refl = to (agree m (suc i) d newest) x

asSort : ∀ {i A} → Interpreted (S i) A → Has A (U i)
asSort {i} a = given (atSuccessor i) a

typeOfSort : ∀ i → Has (U i) (U (suc i))
typeOfSort i = asSort (has _ (atSuccessor i))

more : ∀ i d {A} → Interpreted (S i) A → Interpreted (S (i + d)) A
more i zero a rewrite plusZero i = a
more i (suc d) a rewrite plusSuccessor i d = Raise.raise (i + d) (more i d a)

raise : ∀ {i j A} → i ≤ j → Interpreted (S i) A → Interpreted (S j) A
raise {i} p a with padding p
... | d , refl = more i d a

apply : ∀ {A B f a} → Has f (Pi A B) → Has a A → Has (App f a) (B [ a ])
apply {a = a} (at {m} p v x) y with expose refl p v
... | refl with v
...   | piAt d b with products p
...     | both dom cod = retag (backwards (substAll (single a) cod))
  (given (b a q) (Function.at x q))
  where q = member d (retag dom y)

letAt : ∀ {A v t T} → SN A → SN v → Has (t [ v ]) T → Has (Let A v t) T
letAt {t = t} a v (at {D = D} p b x) = at p b (local D {t = t} a v x)

module Product (i j : Nat) (A B : Term) (a : Has A (U i))
  (b : ∀ x → Has x A → Has (B [ x ]) (U j)) where

  level = max i j
  domain = raise (leftBound i j) (atSort a)
  D = predicate domain

  input : ∀ {x} → Holds D x → Has x A
  input = given (evidence domain)

  body : ∀ x → Holds D x → Interpreted (S level) (B [ x ])
  body x p = raise (rightBound i j) (atSort (b x (input p)))

  F = λ x p → predicate (body x p)
  result = λ x p → evidence (body x p)

  codomain : SN B
  codomain = beforeSub (single (var 0)) {B} (normal (b (var 0) (input (variableAt D 0))))

  product : Has (Pi A B) (U level)
  product = asSort (has _ (form (passive RecordAccessibility.arrow (normal a and codomain and noneLeft))
    (reduces equal) (piAt {F = F} (evidence domain) result)))

  -- The unannotated translation target uses a fixed inert slot here.
  abstractAt : ∀ {T} → SN T → ∀ t → (∀ x → Has x A → Has (t [ x ]) (B [ x ])) →
               Has (Lam A T t) (Pi A B)
  abstractAt n t f = at (reduces equal) (piAt {F = F} (evidence domain) result)
    (introduce D F (normal a) n (λ {x} p → member (result x p) (f x (input p))))

  abstractTerm : ∀ t → (∀ x → Has x A → Has (t [ x ]) (B [ x ])) → Has (Lam A B t) (Pi A B)
  abstractTerm = abstractAt codomain
