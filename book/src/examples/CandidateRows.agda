{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module CandidateRows where

open import Agda.Primitive using (lsuc; _⊔_)
open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (_,_)
open import RawTerms true
open import RawConversion true using (Absent; Select; first; skip; pick)
open import RawExchange true using (Converts; backwards)
open import RawDefinitions true using (dropRaised; substAll)
open import DeclarationCode using (mark; pin)
open import LiteralExchange using (field-at)
open import RecordReduction using (later-key)
open import NestedFields using (laterType; contents)
open import RecordAccessibility using (SN)
open import RecordCandidates
open Dependent using (Transport)
open Dependent.Field using (rows; row)

-- Keep the source order of a dependent telescope. Each field type in
-- its comparison table lives under one extra receiver binder.
data Rows {i ℓ} (R : Term → Candidate i → Set ℓ) :
          (ks : List Nat) → Fields (slots ks) → Candidate i → Set (lsuc i ⊔ ℓ) where
  empty : Rows R [] end (up i base)
  add : ∀ {k A ks xs D} {B : ∀ x → Holds D x → Candidate i} →
        Absent k ks → (move : Transport D B) → R A D →
        (∀ x (p : Holds D x) → Rows R ks (subFields (liftS inner (single x)) xs) (B x p)) →
        Rows R (k ∷ ks) (ren suc A ▹ subFields (pin k) xs) (rows D B k move)

module Inspect {i ℓ} {R : Term → Candidate i → Set ℓ} where
  record Found (A t : Term) : Set (lsuc i ⊔ ℓ) where
    constructor found
    pattern
    field
      predicate : Candidate i
      meaning : R A predicate
      member : Holds predicate t

  read : ∀ {ks xs Q r k} → Rows R ks xs Q → Holds Q r → (p : Select k ks) →
         Found (pick p xs [ r ]) (Get on k r)
  read {r = r} (add {A = A} _ _ d _) (row p _) (first refl _) rewrite dropRaised r A = found _ d p
  read {r = r} (add {k} {xs = xs} _ _ _ tail) (row p q) (skip _ s)
    rewrite laterType s k r xs = read (tail _ p) q s

  -- Process this declaration in its own order. The caller supplies
  -- each projected value at the type determined by its predecessors.
  Need : ∀ {ks} → Fields (slots ks) → Term → Set (lsuc i ⊔ ℓ)
  Need {ks} xs r = ∀ {k D} (p : Select k ks) → R (pick p xs [ r ]) D → Holds D (Get on k r)

  build : ∀ {ks xs Q r} → Rows R ks xs Q → SN r → Need {ks} xs r → Holds Q r
  build empty n _ = lift n
  build {r = r} (add {k} {A} {ks} {xs} {D} absent _ d tail) n get = row p (build (tail _ p) n rest)
    where
      atFirst : R (ren suc A [ r ]) D
      atFirst rewrite dropRaised r A = d
      p = get (first refl absent) atFirst
      rest : Need {ks} (subFields (liftS inner (single (Get on k r))) xs) r
      rest s e rewrite sym (laterType s k r xs) = get (skip (later-key absent s) s) e

-- Every required key is already available on the complete source
-- record. No simultaneous ordering of the two telescopes is needed.
open Inspect

transfer : ∀ {i j ℓ m ks ls xs ys D E r}
           {R : Term → Candidate i → Set ℓ} {S : Term → Candidate j → Set m} →
           (∀ {A B C F t} → R A C → S B F → Converts A B → Holds C t → Holds F t) →
           Rows R ks xs D → Rows S ls ys E → Converts (mark ks xs) (mark ls ys) →
           Holds D r → Holds E r
transfer {ls = ls} {ys = ys} {D} {r = r} {S = S} agree d e eq member =
  build e (terminates D member) get
  where
    get : Need {R = S} {ls} ys r
    get p target with field-at (contents (backwards eq)) p
    ... | q , h with read d member q
    ...   | found _ source value = agree source target (backwards (substAll (single r) h)) value
