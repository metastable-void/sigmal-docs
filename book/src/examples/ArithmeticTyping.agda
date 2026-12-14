{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ArithmeticTyping where

import Agda.Builtin.Sigma
open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Nat using (_+_)
open import RawTerms true
open import RawConversion true using (Both; both; equal)
open import RawTyping true using (Context; env; param; Valid; lookupUnique)
import RawTyping true as T
import RawDefinitions true as D
open import ArithmeticScope using (Prefix; module J; Compare; copy; ordinary; recover; scoped; placed; move)
open import ArithmeticSubstitution using (substitute)
open import ArithmeticProducts using (products)
open import ArithmeticSeparation using (Spine; named; annotated; appliedTo)
import ArithmeticSpines as Spines
import ArithmeticConversion as A
import ArithmeticRoots as Roots
import ArithmeticPreservation as Pr
import ArithmeticSteps as R
import RationalCheck as Q

module In (k : Nat) (Γ : Context) (p : Prefix k Γ) (g : Valid Γ) where
  private
    module C = A.Closure A.Equation (env Γ) (placed k)
    open Spines.Using A.Equation using (argument)

    back : ∀ {t u} → Compare (env Γ) t u → Compare (env Γ) u t
    back q = scoped k Γ p refl (C.reverse (recover k Γ p q))

    chain : ∀ {t u v} → Compare (env Γ) t u → Compare (env Γ) u v → Compare (env Γ) t v
    chain r s = scoped k Γ p refl (C.trans (recover k Γ p r) (recover k Γ p s))

    left : ∀ {X Y : Set} → Both X Y → X
    left (both x _) = x

    right : ∀ {X Y : Set} → Both X Y → Y
    right (both _ y) = y

  -- The derivation may change the type at any intermediate application.
  unique : ∀ {t A B} → Spine t → Γ J.⊢ t ∶ A → Γ J.⊢ t ∶ B → Compare (env Γ) A B
  unique n (J.convert a _ r) b = chain (back r) (unique n a b)
  unique n a (J.convert b _ r) = chain (unique n a b) r
  unique () (J.table′ J.emptyRow) _
  unique () (J.table′ (J.column _ _ _)) _
  unique (named i) (J.variable′ a) (J.variable′ b) = ordinary (D.raw (D.equality (lookupUnique a b)))
  unique annotated (J.lambda _ _ _) (J.lambda _ _ _) = ordinary (D.raw equal)
  unique (appliedTo h) (J.apply′ {A} {B} {a = x} f _) (J.apply′ {P} {Q} u _) =
    move (suc k) k (param Γ A) Γ (single x) p p (D.supply x) (λ _ → refl)
      (right (products k Γ p {A} {B} {P} {Q} (unique h f u)))

  formed : ∀ {t A} → Spine t → Γ J.⊢ t ∶ A → J.Formed Γ A
  formed _ (J.convert _ a _) = J.atLevel _ a
  formed () (J.table′ J.emptyRow)
  formed () (J.table′ (J.column _ _ _))
  formed (named i) (J.variable′ q) = J.atLevel _ (copy (T.Formed.formation (T.lookupFormed g q)))
  formed annotated (J.lambda a b _) = J.atLevel _ (J.product a b)
  formed (appliedTo h) (J.apply′ f x) = J.atLevel _ (substitute (argument k p x)
    (J.Formed.formation (right (J.productParts (J.Formed.formation (formed h f))))))

  first : ∀ {f x A B C} → Spine f → Γ J.⊢ f ∶ Pi A B → Γ J.⊢ App f x ∶ C → Γ J.⊢ x ∶ A
  first h f (J.convert t _ _) = first h f t
  first h f (J.apply′ u a) = J.convert a (J.Formed.formation (left (J.productParts
    (J.Formed.formation (formed h f))))) (left (products k Γ p (unique h u f)))

  atType : ∀ {t u A B} → Spine t → Γ J.⊢ t ∶ A → Γ J.⊢ u ∶ A → Γ J.⊢ t ∶ B → Γ J.⊢ u ∶ B
  atType h t u q = J.convert u (J.Formed.formation (formed h q)) (unique h t q)

  module Calls = Roots.Calls Compare Γ Spine appliedTo first atType
  open Calls public using (Preserves; headStep; operator)
  open Roots.Installed.Types k Γ p g

  module Fold = Calls.Fold {elim} {nat} {zeroN} {succ} (named (k + 9))
    (appliedTo (named (k + 10))) (copy elimOK) (copy s)
  open Fold public using (zeroStep; nextStep)

  module Sign = Calls.Sign {placed k R.Steps.abs} {int} {nat} {succ}
    (appliedTo (appliedTo (appliedTo (named (k + 5))))) (copy a) (copy s)

  positive : ∀ x → Preserves (App (placed k R.Steps.abs) (App (placed k Pr.plus) x)) x
  positive = Sign.pos (appliedTo (named (k + 7))) (copy (earlierArrow {A = A.here Q.N} {A.here Q.I} (Roots.old Pr.plusOK)))

  negative : ∀ x → Preserves (App (placed k R.Steps.abs) (App (placed k Pr.minus) x)) (App succ x)
  negative = Sign.neg (appliedTo (named (k + 6))) (copy (earlierArrow {A = A.here Q.N} {A.here Q.I} (Roots.old Pr.minusOK)))

  beta : ∀ {A B t x} → Preserves (App (Lam A B t) x) (t [ x ])
  beta {A} {B} {t} {x} {X} q = given (Agda.Builtin.Sigma.snd (operator q))
    where
      given : ∀ {C} → Γ J.⊢ Lam A B t ∶ C → Γ J.⊢ t [ x ] ∶ X
      given (J.convert l _ _) = given l
      given f@(J.lambda _ _ body) = atType (appliedTo annotated) (J.apply′ f arg)
        (substitute (argument k p arg) body) q
        where arg = first annotated f q
