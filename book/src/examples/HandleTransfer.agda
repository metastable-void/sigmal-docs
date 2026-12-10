{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module HandleTransfer where

open import FunctionTerms
open import FunctionConversion using (U)
open import FunctionTyping
open import FunctionChecking using (yes; no; incomplete; module Check)
open import FunctionNormalization using (module WithBudget; natEq)
open import Agda.Builtin.Nat using (_<_)
open import Agda.Builtin.Bool using (true; false)

-- The context is H : U 0, pass : H → H, h : H. The contract of pass
-- transfers the single grant in its argument to its result.
context : Context
context = param (param (param nil (U 0)) (Pi (var 0) (var 1))) (var 1)

data Usage : Set where
  transferred unavailable unsupported : Usage

-- The two positions identify pass and the binding that currently owns the
-- grant. In this fragment all bindings newer than pass are handle bindings.
-- A successful subterm returns the grant in its result.
usage : ∀ {Γ t T} → Nat → Nat → Γ ⊢ t ∶ T → Usage
usage op owner (variable′ {i = i} _) with natEq i owner
... | yes _ = transferred
... | no _ with i < op
...   | true = unavailable
...   | false = unsupported
usage op owner (apply′ {f = var i} f x) with natEq i op
... | yes _ = usage op owner x
... | no _ = unsupported
usage op owner (apply′ {f = node _ _} f x) = unsupported
usage op owner (let′ a x t) with usage op owner x
... | transferred = usage (suc op) 0 t
... | unavailable = unavailable
... | unsupported = unsupported
usage op owner (convert t _ _) = usage op owner t
usage op owner (universe′ _) = unsupported
usage op owner (product _ _) = unsupported
usage op owner (lambda _ _ _) = unsupported

data Result : Set where
  checked : Usage → Result
  illTyped outOfSteps : Result

check : Term → Result
check t with WithBudget.replay 2 context (var 2) t
... | yes interface = checked (usage 1 0 (Check.Interface.resultTerm interface))
... | no _ = illTyped
... | incomplete _ = outOfSteps

once twice forwarded : Term
once = App (var 1) (var 0)
twice = Let (var 2) once (App (var 2) (var 1))
forwarded = Let (var 2) once (App (var 2) (var 0))

onceOK : check once ≡ checked transferred
onceOK = refl

twiceFails : check twice ≡ checked unavailable
twiceFails = refl

forwardedOK : check forwarded ≡ checked transferred
forwardedOK = refl

wrongArgument : check (App (var 1) (var 1)) ≡ illTyped
wrongArgument = refl

typeAliasOutsideFragment : check (Let (U 0) (var 2) (var 1)) ≡ checked unsupported
typeAliasOutsideFragment = refl

sameAfterReduction : Reduce (env context) twice once
sameAfterReduction = letR
