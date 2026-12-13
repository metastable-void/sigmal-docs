{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordChecking where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (_,_)
open import Agda.Builtin.Nat using (_+_)
open import RawTerms true
open import RawConversion true using (Empty)
open import RawTyping true using (env)
open import RawChecking true
open import RecordConversion using (Limit; unfinished; check)
import RecordHeads as H

adapt : ∀ {A B : Set} → (A → B) → (B → A) → Judgment Limit A → Judgment Limit B
adapt f g (yes a) = yes (f a)
adapt f g (no n) = no (λ b → n (g b))
adapt f g (incomplete e) = incomplete e

asSort : ∀ {Γ T} → Judgment Limit (H.Exposes Γ T H.sort) → Judgment Limit (SortHead Γ T)
asSort = adapt (λ { (H.level i p) → i , p }) (λ { (i , p) → H.level i p })

asProduct : ∀ {Γ T} → Judgment Limit (H.Exposes Γ T H.arrow) → Judgment Limit (ProductHead Γ T)
asProduct = adapt (λ { (H.function A B a p) → head A B a p })
                  (λ { (head A B a p) → H.function A B a p })

limited : Nat → Conversion Limit
Conversion.compare (limited b) {Γ} {A} {B} _ _ _ = check b (env Γ) A B
Conversion.asSort (limited b) g a = asSort (H.expose b g a H.sort)
Conversion.asProduct (limited b) g a = asProduct (H.expose b g a H.arrow)
Conversion.asRecord (limited b) on g a = H.expose b g a H.recordType

module Run (b : Nat) where
  open Check (limited b) public

open Requests
open Persistence

finished : ∀ {P} {j : Judgment Limit P} → Settled j → j ≡ incomplete unfinished → Empty
finished proved ()
finished refuted ()

query-stable : ∀ b d q → Settled (query (limited b) q) →
               query (limited (b + d)) q ≡ query (limited b) q
query-stable b d (compareTypes {Γ} {A} {B} g a c) done =
  RecordConversion.stable b d (env Γ) A B (finished done)
query-stable b d (exposeSort g a) done =
  cong asSort (H.stable b d g a H.sort (λ e → finished done (cong asSort e)))
query-stable b d (exposeProduct g a) done =
  cong asProduct (H.stable b d g a H.arrow (λ e → finished done (cong asProduct e)))
query-stable b d (exposeRecord on g a) done = H.stable b d g a H.recordType (finished done)

-- Covers raw context validation, inference, checking and interface replay.
stable : ∀ {P} b d (p : Plan P) → Settled (run (limited b) p) →
         run (limited (b + d)) p ≡ run (limited b) p
stable b d = persist (limited b) (limited (b + d)) (query-stable b d)
