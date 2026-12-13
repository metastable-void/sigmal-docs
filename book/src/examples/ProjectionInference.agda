{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ProjectionInference where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawTerms true
open import RawConversion true using (Absent; none; miss; Empty; both; equal)
open import Agda.Builtin.Nat using (_+_)
open import RawDefinitions true using (raw)
open import RawTyping true
open import RawPreservation true using (follow)
open import RawEquality true using (Judgment; yes; no; incomplete; natEq)
open import RecordConversion using (absent; Limit; unfinished)
open import RecordHeads using (Exposes; recordType; declaration; expose; stable)

Selection : Term → Nat → Term → Set
Selection r k R = Σ Term (Field on r k R)

-- The key list gets shorter even when substituting a projection grows the tail.
find : ∀ {Γ R i} r k ks → Row on Γ ks R i →
       (∀ {j B} → Field on r j R B → Γ ⊢ Get on j r ∶ B) → (Absent k ks → Empty) → Selection r k R
find r k [] emptyRow typed present with present none
... | ()
find r k (j ∷ ks) (column _ _ b) typed present with natEq k j
... | yes refl = _ , head
... | no n with find r k ks (subRow (argument (typed head)) b) (λ f → typed (next f))
                   (λ a → present (miss n a))
...   | _ , f = _ , next f

needsRecord : ∀ {Γ r T k A} → Γ ⊢ r ∶ T → Γ ⊢ Get on k r ∶ A → Exposes Γ T recordType
needsRecord t (convert p _ _) = needsRecord t p
needsRecord t (get′ h u _) = declaration h (unique t u)

-- A different derivation can inspect a different convertible declaration.
needsField : ∀ {Γ r k R ks i A} → Row on Γ ks R i → Γ ⊢ r ∶ R →
             Γ ⊢ Get on k r ∶ A → Selection r k R
needsField h t (convert p _ _) = needsField h t p
needsField h t (get′ _ u f) with follow f h (get′ h t) (unique u t) (raw equal)
... | B , both q _ = B , q

Typed : Context → Term → Set
Typed Γ t = Σ Term (λ A → Γ ⊢ t ∶ A)

lookup : ∀ {Γ r T} → Γ ⊢ r ∶ T → ∀ k → Judgment Limit (Exposes Γ T recordType) →
         Judgment Limit (Typed Γ (Get on k r))
lookup t k (incomplete e) = incomplete e
lookup t k (no n) = no (λ { (_ , p) → n (needsRecord t p) })
lookup {r = r} t k (yes (declaration {ks} h eq)) with convert t (table′ h) eq
... | u with absent k ks
...   | yes a = no (λ { (_ , p) → reject (needsField h u p) })
  where
    reject : Selection r k _ → Empty
    reject (_ , f) = absentField h (get′ h u) f a
...   | no present with find r k ks h (get′ h u) present
...     | A , f = yes (A , get′ h u f)

infer : Nat → ∀ {Γ r T} → Valid Γ → Γ ⊢ r ∶ T → ∀ k → Judgment Limit (Typed Γ (Get on k r))
infer fuel g t k = lookup t k (expose fuel g (typeFormed g t) recordType)

extend : ∀ fuel extra {Γ r T} (g : Valid Γ) (t : Γ ⊢ r ∶ T) k →
         (infer fuel g t k ≡ incomplete unfinished → Empty) →
         infer (fuel + extra) g t k ≡ infer fuel g t k
extend fuel extra g t k ok = cong (lookup t k)
  (stable fuel extra g (typeFormed g t) recordType (λ e → ok (cong (lookup t k) e)))

module Example where
  open import RecordTyping using ()
  open RecordTyping.Example using (valid; r; literal-ok; receiver)
  module Alias = RecordHeads.Example

  data Answer : Set where
    returns : Term → Answer
    rejected pending : Answer

  result : ∀ {Γ t} → Judgment Limit (Typed Γ t) → Answer
  result (yes (A , _)) = returns A
  result (no _) = rejected
  result (incomplete _) = pending

  item : result (infer 0 valid receiver 30) ≡ returns (Get on 10 r)
  item = refl
  method : result (infer 0 valid receiver 20) ≡
           returns (Pi (Get on 10 r) (ren suc (Get on 10 r)))
  method = refl
  alias-type : result (infer 0 Alias.valid (variable′ hereP) 7) ≡ returns (var 2)
  alias-type = refl
  missing : result (infer 0 valid receiver 40) ≡ rejected
  missing = refl
  unknown : result (infer 0 valid (variable′ hereP) 30) ≡ rejected
  unknown = refl
  delayed : result (infer 0 valid literal-ok 30) ≡ pending
  delayed = refl
  enough : result (infer 1 valid literal-ok 30) ≡ returns (Get on 10 r)
  enough = refl
  delayed-miss : result (infer 0 valid literal-ok 40) ≡ pending
  delayed-miss = refl
  enough-to-reject : result (infer 1 valid literal-ok 40) ≡ rejected
  enough-to-reject = refl
