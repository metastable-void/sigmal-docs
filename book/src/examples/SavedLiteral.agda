{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module SavedLiteral where

open import Agda.Builtin.Bool using (true)
open import RawTerms true
open import RawConversion true using (U; Empty)
open import RawDefinitions true using (dropRaised)
open import RawTyping true using (_⊢_∶_; Context; param; env; local; skipP; hereD; renameTyped; weakenD; weakenP)
open import ArithmeticScope using (Prefix; Fixed; module J; copy)
open import ArithmeticSubstitution using (inline; raised)
import ArithmeticConversion as A
import PreludeRationals as L
open import RationalClient using (Rat; module Installed)
open import RationalLiteral using (nonnegative)
open import RationalExamples using (module Half)
import RationalWitness as W

-- The initializer can need the generated equations. After substitution its
-- references must skip the parameter of the returned function.
module Save (k : Nat) (Γ : Context) (p : Prefix k Γ) (A x : Term)
            (a : Γ ⊢ A ∶ U 0) (value : Γ J.⊢ x ∶ A) where
  B = ren suc A
  C = ren suc B
  body = Lam B C (var 1)
  kind : local Γ A x ⊢ B ∶ U 0
  kind = renameTyped weakenD a

  function : local Γ A x J.⊢ body ∶ Pi B C
  function = J.lambda (copy kind) (copy (renameTyped weakenP kind)) (J.variable′ (skipP hereD))

  bound : Γ J.⊢ Let A x body ∶ (Pi B C [ x ])
  bound = J.let′ (copy a) value function

  under : sub (liftS inner (single x)) C ≡ B
  under = raised (single x) B ∙ cong (ren suc) (dropRaised x A)

  retarget : ∀ u v → u ≡ A → v ≡ B → Γ J.⊢ Lam u v (ren suc x) ∶ Pi u v →
             Γ J.⊢ Lam A B (ren suc x) ∶ Pi A B
  retarget ._ ._ refl refl t = t

  after : Γ J.⊢ Lam A B (ren suc x) ∶ Pi A B
  after = retarget _ _ (dropRaised x A) under (inline k p bound)

module Example = Save 29 L.Δ W.Standard.installed Rat
  (Installed.value (nonnegative 1) 2) Installed.Client.formed Half.result

-- A stale reference keeps the old index after one definition was removed.
stale : Fixed 31 30 var → Empty
stale keep with keep 0
... | ()

-- Removing a declaration inside the arithmetic prefix would also move slot 1.
removeMake : ∀ x → Fixed 0 0 (single x) → Empty
removeMake x keep with keep 1
... | ()

-- Replace the parameter type of Make with U 0, leaving its slot intact.
replaceType : Context → Context
replaceType (param Γ _) = param Γ (U 0)
replaceType Γ = Γ

sameEnvironment : env (replaceType A.Δ) ≡ A.site
sameEnvironment = refl

originalSignature : Prefix 0 A.Δ
originalSignature = refl

wrongSignature : Prefix 0 (replaceType A.Δ) → Empty
wrongSignature ()
