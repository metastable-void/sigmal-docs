{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ComputableRows where

open import Agda.Primitive using (lsuc)
open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import RawTerms true
open import RawConversion true using (U; Both; OneField; One; Select; Absent; pick; both; equal)
open import RawExchange true using (reduces)
open import RawDefinitions true using (asRenaming)
open import DeclarationCode using (mark; pin)
open import DeclarationSteps using (pinRigid)
open import RigidSubstitution using (RigidSub; bare)
open import CodeReflection using (pull; pullFields)
open import WellFounded using (intro; _≤_)
open import RecordAccessibility using (SN; Children; under; substField; passive; empty; entries; column;
  _and_; noneLeft)
open import RecordCandidates
open import CandidateRows using (Rows; add; module Inspect)
open import ComputableTypes
open import CandidateUniverses using (S; agree)
open import ComputableFunctions using (Has; given; raise; atSort; asSort; member)
open import IndexedLevelProposal using (level)
open Interpreted

-- A field reference becomes either a shifted variable or a projection
-- from the fresh receiver. Neither can introduce an extra contraction.
shift : ∀ {t} → SN t → SN (ren suc t)
shift {t} p rewrite sym (asRenaming suc t) = go p
  where
    go : ∀ {t} → SN t → SN (sub (λ i → var (suc i)) t)
    go {t} (intro _ h) = intro _ λ u q → step (pull {σ = λ i → var (suc i)} t (λ _ → bare) q)
      where
        step : ∀ {u} → Σ Term (λ v → Both (One t v)
          (sub (λ i → var (suc i)) v ≡ u)) → SN u
        step (_ , both q refl) = go (h _ q)

replace : ∀ {σ ds} {xs : Fields ds} → RigidSub σ → Children xs → Children (subFields σ xs)
replace {σ} {ds} {xs} h (intro _ f) = intro _ λ ys p → step (pullFields xs h p)
  where
    step : ∀ {ys} → Σ (Fields ds) (λ zs → Both (OneField xs zs)
      (subFields σ zs ≡ ys)) → Children ys
    step (_ , both q refl) = replace h (f _ q)

cells : ∀ {n ks xs D} → Rows (Meaning (S n)) ks xs D → Children xs
cells CandidateRows.empty = noneLeft
cells {n} (add {k} {xs = xs} {D} _ _ a rest) =
  shift (terminates (types (S n)) (has _ a)) and
  replace (pinRigid k) (under (subFields σ) (substField σ) {xs} (cells (rest _ (variableAt D 0))))
  where σ = liftS inner (single (var 0))

TableAt : ∀ n (ks : List Nat) → Fields (slots ks) → Set (lsuc (level n))
TableAt n ks xs = Σ (Candidate (level n)) (Rows (Meaning (S n)) ks xs)

meaning : ∀ {n ks xs D} → Rows (Meaning (S n)) ks xs D → Meaning (S n) (mark ks xs) D
meaning d = form (passive column (passive empty noneLeft and
  passive entries (passive empty noneLeft and cells d) and noneLeft)) (reduces equal) (rowAt d)

sortOf : ∀ {n ks xs} → TableAt n ks xs → Has (mark ks xs) (U n)
sortOf (_ , d) = asSort (has _ (meaning d))

get : ∀ {n ks xs r k} → TableAt n ks xs → Has r (mark ks xs) →
      (p : Select k ks) → Has (Get on k r) (pick p xs [ r ])
get (_ , d) t p with Inspect.read d (member (meaning d) t) p
... | Inspect.found _ a v = given a v

extend : ∀ {n i k ks xs A} → i ≤ n → Absent k ks → Has A (U i) →
         (∀ x → Has x A → TableAt n ks (subFields (liftS inner (single x)) xs)) →
         TableAt n (k ∷ ks) (ren suc A ▹ subFields (pin k) xs)
extend {n} {ks = ks} {xs} le absent a tail = _ , add {B = B} absent move (evidence d) rest
  where
    d = raise le (atSort a)
    body = λ x p → tail x (given (evidence d) p)
    B = λ x p → fst (body x p)
    rest = λ x p → snd (body x p)
    move = tailTransport {ks = ks} {xs} {D = predicate d} B (agree n n) rest
