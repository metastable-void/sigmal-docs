{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module NestedReplay where

open import Agda.Builtin.Bool using (true)
open import RawTerms true
open import RawConversion true using (U)
open import RawTyping true using (Context; nil; param; local)
open import NestedChecking using (module Run)
open import RecordReplay using (Verdict; outcome; accepted; rejected; pending)
import RecordReplay as Fixed
open import RecordTyping using ()
open RecordTyping.Example using (Γ; R)
open import CompareDeclarations using (module Cases)
open Cases using (original; swapped; wrong)
open import NestedExamples using (method; extract; Δ; reordered; box; before; after; captured)

replay : Nat → Context → Term → Term → Verdict
replay b Ψ T t = outcome (Run.replay b Ψ T t)

-- The parameter's declaration and the function's domain list X and Y
-- in opposite orders. The result refers to both fields of the argument.
forward = Lam swapped method (App (extract original) (var 0))
forwarded : replay 0 nil (Pi swapped method) forward ≡ accepted
forwarded = refl
fixed-order : Fixed.replay 0 nil (Pi swapped method) forward ≡ rejected
fixed-order = refl
bad-domain : replay 0 (param nil wrong) original (var 0) ≡ rejected
bad-domain = refl
bad-codomain : replay 0 (param nil original) wrong (var 0) ≡ rejected
bad-codomain = refl

-- A projection from the outer receiver cannot change into one from the inner receiver.
same-source : replay 0 (param nil before) after (var 0) ≡ accepted
same-source = refl
wrong-source : replay 0 (param nil before) captured (var 0) ≡ rejected
wrong-source = refl

crossed = App (extract original) reordered
no-steps : replay 0 Δ (Pi (var 2) (var 2)) crossed ≡ pending
no-steps = refl
both-fields : replay 1 Δ (Pi (var 2) (var 2)) crossed ≡ pending
both-fields = refl
right-result : replay 2 Δ (Pi (var 2) (var 2)) crossed ≡ accepted
right-result = refl
reversed-result : replay 2 Δ (Pi (var 1) (var 3)) crossed ≡ rejected
reversed-result = refl

-- An initializer has a different declaration from the one stored in the
-- outer record. Its sibling's type depends on that initializer.
package = param Δ (var 2)
packed = Rec on (6 ∷ 5 ∷ []) (box original) (var 0 ▹ ren suc reordered ▹ end)
nested-field : replay 1 package (box swapped) packed ≡ accepted
nested-field = refl
item : replay 2 package (var 3) (Get on 6 packed) ≡ accepted
item = refl
absent : replay 2 package (var 3) (Get on 7 packed) ≡ rejected
absent = refl

alias = Let (U 1) swapped (var 0)
delayed = Rec on (0 ∷ 1 ∷ 2 ∷ []) alias (var 2 ▹ var 1 ▹ var 0 ▹ end)
unexposed : replay 0 Δ original delayed ≡ pending
unexposed = refl
exposed : replay 1 Δ original delayed ≡ accepted
exposed = refl

-- Reordering cannot hide an ill-typed field, an extra entry or a bad local.
unused : replay 1 Γ (var 1) (Get on 30 Fixed.bad-method) ≡ rejected
unused = refl
invalid : replay 1 (local Γ R (var 0)) (U 1) R ≡ rejected
invalid = refl
forward-reference : replay 0 nil (U 1) (RCons on 0 (var 0) (RCons on 1 (U 0) (RNil on))) ≡ rejected
forward-reference = refl
duplicate : replay 0 Γ Fixed.one (Rec on (8 ∷ 8 ∷ []) Fixed.one (var 0 ▹ var 0 ▹ end)) ≡ rejected
duplicate = refl
missing : replay 0 Γ Fixed.one (Rec on [] Fixed.one end) ≡ rejected
missing = refl
surplus : replay 0 Γ Fixed.one (Rec on (8 ∷ 9 ∷ []) Fixed.one (var 0 ▹ var 0 ▹ end)) ≡ rejected
surplus = refl

-- These tests leave the typing evidence abstract. A verdict that needs to
-- inspect a derivation before it can return an answer cannot reduce here.
module WithAbstractEvidence where
  open import NestedChecking using (module Conversion; limited; Typed)
  open import NestedTyping using (Valid; Formed)
  open import RawEquality true using (Judgment; yes; no; incomplete)
  open import RecordConversion using (Limit)
  open import Agda.Builtin.Sigma using (_,_)
  open import Agda.Builtin.Maybe using (Maybe; just; nothing)

  reordered-field : ∀ {Ψ} (g : Valid Ψ) (a : Formed Ψ (box original)) (b : Formed Ψ (box swapped)) →
                    outcome (Conversion.compare (limited 0) g a b) ≡ accepted
  reordered-field _ _ _ = refl

  changed-field : ∀ {Ψ} (g : Valid Ψ) (a : Formed Ψ (box original)) (b : Formed Ψ (box wrong)) →
                  outcome (Conversion.compare (limited 0) g a b) ≡ rejected
  changed-field _ _ _ = refl

  inferred : ∀ {Ψ t} → Judgment Limit (Typed Ψ t) → Maybe Term
  inferred (yes (A , _)) = just A
  inferred (no _) = nothing
  inferred (incomplete _) = nothing

  receiver = Get on 5 (var 0)
  third-field : ∀ (g : Valid (param nil (box swapped))) →
    inferred (Run.infer 0 g (Get on 2 receiver)) ≡
    just (Pi (Get on 0 receiver) (Get on 1 (ren suc receiver)))
  third-field _ = refl

  absent-field : ∀ (g : Valid (param nil (box swapped))) →
    outcome (Run.infer 0 g (Get on 3 receiver)) ≡ rejected
  absent-field _ = refl
