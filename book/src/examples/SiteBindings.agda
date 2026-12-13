{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module SiteBindings where

open import Agda.Builtin.Sigma using (_,_)
open import FunctionTerms using (Nat; suc; Term; _≡_; refl; _∙_; App; var)
open import FunctionConversion using (Both; both)
open import FunctionChecking using (Decide; yes; no)
open import FunctionNormalization using (natEq)
open import LocalSiteReplay using (Value; brand; pair; Anchor; first; module Owner)
open import ClosedSymbols using (Input; local)
open import FamilyComparison using (module Declarations)
open import RecordFieldComparison using (Result; Attempt; done; pending; invalid; stopped; decision)
import SymbolBootstrap as S
import IntegerProfile as P
import HeaderBindings as H
import FamilyConstructors as F

open Declarations (Input Nat) using (Declaration)
open Owner Nat Nat Anchor
open S.Routes Nat
open S.Inference Nat natEq

sameOrigin : (x y : Origin) → Decide (x ≡ y)
sameOrigin (at u d s a) (at v e t b) with natEq u v | natEq d e | sameTree s t | same a b
... | yes refl | yes refl | yes refl | yes refl = yes refl
... | no miss | _ | _ | _ = no λ { refl → miss refl }
... | _ | no miss | _ | _ = no λ { refl → miss refl }
... | _ | _ | no miss | _ = no λ { refl → miss refl }
... | _ | _ | _ | no miss = no λ { refl → miss refl }

-- Two pinned units each return the symbol of one local declaration.
owner : Nat → Value Origin
owner u = Declaration.finish u 7 (brand first)

standard : P.Carrier → Origin
standard P.natural = at 3 7 (brand first) first
standard P.signed = at 5 7 (brand first) first

-- The checker aligns every defining occurrence in one numbering with
-- its independently known origin. A private table alone cannot do this.
module Import (src : Value Origin) (v : Value Nat) (table : Table) where
  Good : Table → Set
  Good t = read (load src t) v ≡ done src
  verification = decision (CompareTrees.verify sameOrigin src table v)

  supply : Nat → Attempt Origin
  supply n with verification
  ... | invalid = invalid
  ... | stopped _ = pending
  ... | done _ with load src (infer v) n
  ...   | invalid = invalid
  ...   | stopped _ = pending
  ...   | done s = done s

  module Family = H.WithSites sameOrigin standard supply

  -- Every table that accounts for this whole value must agree at the slot.
  Evidence : Nat → Set
  Evidence n = Both (Good table) (Both (Occurs v n)
    (∀ t → Good t → load src t n ≡ done (standard P.natural)))

  observed : ∀ n → Family.Certified (local n) → Evidence n
  observed n (both _ ok) with verification | ok
  ... | invalid | ()
  ... | stopped _ | ()
  ... | done valid | q with find v n | q
  ...   | no _ | ()
  ...   | yes (p , used) | r with pick src p in key | r
  ...     | invalid | ()
  ...     | stopped _ | ()
  ...     | done _ | refl = both valid (both (p , used) λ t good →
    Reading.atPath (load src t) v p used good ∙ key)

  witness : ∀ n d {b} → Family.resolve (local n) d ≡ F.ready b → Evidence n
  witness n d success = observed n (Family.confirmed (local n) d success)

  one : Nat → Declaration → F.Result Term
  one n declaration = Family.inFamily (local n) declaration 0 (H.numeral 1)

sameNumber : ∀ i → natEq i i ≡ yes refl
sameNumber 0 = refl
sameNumber (suc i) rewrite sameNumber i = refl

-- In separate numberings either owner may use slot 0.
separate : ∀ u → Import.supply (owner u) (brand 0) (infer (brand 0)) 0 ≡
                 done (at u 7 (brand first) first)
separate u rewrite sameNumber u = refl

-- Within one numbering, no decoder can give a slot two distinct origins.
consistent : ∀ (decode : Nat → Result Nat Origin) n {a b} →
             read decode (pair (brand n) (brand n)) ≡ done (pair (brand a) (brand b)) → a ≡ b
consistent decode n eq with decode n | eq
... | invalid | ()
... | stopped _ | ()
... | done _ | refl = refl

expected = pair (owner 3) (owner 4)
original = pair (brand 0) (brand 1)
renamed = pair (brand 1) (brand 0)
collapsed = pair (brand 0) (brand 0)

module Original = Import expected original (infer original)
module Renamed = Import expected renamed (infer renamed)

viaOriginal : Original.one 0 H.numbers ≡ F.ready (App (App (var 3) (var 2)) (App (var 4) (var 2)))
viaOriginal = refl

origin : Original.supply 0 ≡ done (standard P.natural)
origin = refl

renumbered : Renamed.supply 1 ≡ Original.supply 0
renumbered = refl

viaRenamed : Renamed.one 1 H.numbers ≡ Original.one 0 H.numbers
viaRenamed = refl

wrongOwner : Renamed.one 0 H.numbers ≡ F.invalid
wrongOwner = refl

wrongKeys : Original.one 0 H.swapped ≡ F.invalid
wrongKeys = refl

stale : Import.one expected renamed (infer original) 1 H.numbers ≡ F.invalid
stale = refl

collision : Import.one expected collapsed (infer collapsed) 0 H.numbers ≡ F.invalid
collision = refl

alias : Import.one (pair (owner 3) (owner 3)) collapsed (infer collapsed) 0 H.numbers ≡
        Original.one 0 H.numbers
alias = refl

extra : Table
extra 2 = done (left here)
extra n = infer original n

unobserved : Import.one expected original extra 2 H.numbers ≡ F.unfinished
unobserved = refl

missing : Table
missing 1 = stopped 1
missing n = infer original n

incomplete : Import.one expected original missing 0 H.numbers ≡ F.unfinished
incomplete = refl
