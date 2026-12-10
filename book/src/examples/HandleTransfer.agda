{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module HandleTransfer where

open import FunctionTerms
open import FunctionConversion using (U)
open import FunctionTyping
open import FunctionChecking using (yes; no; incomplete; module Check)
open import FunctionNormalization using (module WithBudget; natEq)
-- Oldest first: Tag : U 0, H : U 0, tag : H → Tag, pass : H → H, h : H.
context : Context
context = param withPass (var 2)
  where
    types = param (param nil (U 0)) (U 0)
    withTag = param types (Pi (var 0) (var 2))
    withPass = param withTag (Pi (var 1) (var 2))

data Role : Set where
  handle copyable transferFn borrowFn other : Role

roleAt : List Role → Nat → Role
roleAt [] i = other
roleAt (r ∷ rs) zero = r
roleAt (r ∷ rs) (suc i) = roleAt rs i

data Usage : Set where
  transferred retained unavailable unsupported : Usage

useHandle : Usage → Nat → Nat → Usage
useHandle success owner i with natEq i owner
... | yes _ = success
... | no _ = unavailable

-- tag borrows the current holder directly and returns a copyable value.
borrow : List Role → Nat → Term → Usage
borrow roles owner (var i) with roleAt roles i
... | handle = useHandle retained owner i
... | _ = unsupported
borrow roles owner (node _ _) = unsupported

-- If the initializer moved the grant, it must leave this scope in the result.
-- Exercising cleanup of an owner left behind requires a larger fragment.
leaveOwner : Usage → Usage
leaveOwner retained = unsupported
leaveOwner result = result

usage : ∀ {Γ t T} → List Role → Nat → Γ ⊢ t ∶ T → Usage
usage roles owner (variable′ {i = i} _) with roleAt roles i
... | handle = useHandle transferred owner i
... | copyable = retained
... | _ = unsupported
usage roles owner (apply′ {f = var i} {a = a} f x) with roleAt roles i
... | transferFn = usage roles owner x
... | borrowFn = borrow roles owner a
... | _ = unsupported
usage roles owner (apply′ {f = node _ _} f x) = unsupported
usage roles owner (let′ a x t) with usage roles owner x
... | transferred = leaveOwner (usage (handle ∷ roles) 0 t)
... | retained = usage (copyable ∷ roles) (suc owner) t
... | unavailable = unavailable
... | unsupported = unsupported
usage roles owner (convert t _ _) = usage roles owner t
usage roles owner (universe′ _) = unsupported
usage roles owner (product _ _) = unsupported
usage roles owner (lambda _ _ _) = unsupported

data Result : Set where
  checked : Usage → Result
  illTyped outOfSteps : Result

check : Term → Result
check t with WithBudget.replay 2 context (var 3) t
... | yes interface = checked (usage (handle ∷ transferFn ∷ borrowFn ∷ other ∷ other ∷ []) 0
                                    (Check.Interface.resultTerm interface))
... | no _ = illTyped
... | incomplete _ = outOfSteps

once twice forwarded : Term
once = App (var 1) (var 0)
twice = Let (var 3) once (App (var 2) (var 1))
forwarded = Let (var 3) once (App (var 2) (var 0))

onceOK : check once ≡ checked transferred
onceOK = refl

twiceFails : check twice ≡ checked unavailable
twiceFails = refl

forwardedOK : check forwarded ≡ checked transferred
forwardedOK = refl

wrongArgument : check (App (var 1) (var 1)) ≡ illTyped
wrongArgument = refl

typeAliasOutsideFragment : check (Let (U 0) (var 3) (var 1)) ≡ checked unsupported
typeAliasOutsideFragment = refl

sameAfterReduction : Reduce (env context) twice once
sameAfterReduction = letR

-- tag h; pass h
borrowThenMove : check (Let (var 4) (App (var 2) (var 0)) (App (var 2) (var 1))) ≡ checked transferred
borrowThenMove = refl

-- After binding moved = pass h, try to borrow either h or moved, then return moved.
readAfterMove : Nat → Term
readAfterMove i = Let (var 3) once (Let (var 5) (App (var 3) (var i)) (var 1))

borrowOld : check (readAfterMove 1) ≡ checked unavailable
borrowOld = refl

borrowOwner : check (readAfterMove 0) ≡ checked transferred
borrowOwner = refl
