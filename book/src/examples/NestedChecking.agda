{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module NestedChecking where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (_,_)
open import Agda.Builtin.Nat using (_+_)
open import RawTerms true
open import RawConversion true using (both)
open import RawChecking true using (module Using; module Model; Judgment)
open import RecordConversion using (Limit)
open import RecordHeads using (sort; arrow; recordType)
open import RecordChecking using (adapt; finished)
open import NestedTyping using (unique; Formed)
open import NestedApplications using (In)
open import NestedReduction using (validType)
open import NestedTransport using (subRow; argument)
open import NestedConversion using (productParts; module Compare)
import NestedHeads as H
import NestedInputs as I

module S = Model.Support

byKey : Model.Support In
S.RecordHead byKey on Γ T = H.Exposes Γ T recordType
S.validType byKey = validType
S.uniqueT byKey = unique
S.domains byKey p with productParts p
... | both h _ = h
S.tail byKey g x = subRow (argument g x)
S.see byKey on _ _ (H.declaration h t eq) = Model.view h t eq
S.inputs byKey on = I.inputs
S.needsLiteral byKey on = I.shape
S.needsProjection byKey on = I.requires
S.choose byKey on = I.projectAt

open Using In byKey public

asSort : ∀ {Γ T} → Judgment Limit (H.Exposes Γ T sort) → Judgment Limit (SortHead Γ T)
asSort = adapt (λ { (H.level i p) → i , p }) (λ { (i , p) → H.level i p })

asProduct : ∀ {Γ T} → Judgment Limit (H.Exposes Γ T arrow) → Judgment Limit (ProductHead Γ T)
asProduct = adapt (λ { (H.function A B a p) → head A B a p })
                  (λ { (head A B a p) → H.function A B a p })

limited : Nat → Conversion Limit
-- Project only the evidence the comparison needs. Pattern matching on
-- atLevel here would evaluate the type preservation proof before comparison.
Conversion.compare (limited b) g p q = Compare.check g (Formed.formation p) (Formed.formation q) b
Conversion.asSort (limited b) g a = asSort (H.expose b g a sort)
Conversion.asProduct (limited b) g a = asProduct (H.expose b g a arrow)
Conversion.asRecord (limited b) on g a = H.expose b g a recordType

module Run (b : Nat) where
  open Check (limited b) public

open Requests
open Persistence

query-stable : ∀ b d q → Settled (query (limited b) q) →
               query (limited (b + d)) q ≡ query (limited b) q
query-stable b d (compareTypes g p q) = Compare.persists g (Formed.formation p) (Formed.formation q) b d
query-stable b d (exposeSort g a) done =
  cong asSort (H.stable b d g a sort (λ e → finished done (cong asSort e)))
query-stable b d (exposeProduct g a) done =
  cong asProduct (H.stable b d g a arrow (λ e → finished done (cong asProduct e)))
query-stable b d (exposeRecord on g a) done = H.stable b d g a recordType (finished done)

-- Covers raw context validation, inference, checking and interface replay.
stable : ∀ {P} b d (p : Plan P) → Settled (run (limited b) p) →
         run (limited (b + d)) p ≡ run (limited b) p
stable b d = persist (limited b) (limited (b + d)) (query-stable b d)
