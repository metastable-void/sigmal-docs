{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ArithmeticTyping where

import Agda.Builtin.Sigma
open import Agda.Builtin.Bool using (true)
open import RawTerms true
open import RawTyping true using (Context; env)
open import RawConversion true using (Both; both)
import ArithmeticUniqueness as Types
open import ArithmeticScope using (Prefix; placed; module With)
open import ArithmeticSubstitution using (module Under)
import ArithmeticProducts as P
import ArithmeticFunctions as L
import FunctionTerms as F
import ArithmeticConversion as A
import ArithmeticRoots as Roots
import ArithmeticPreservation as Pr
import ArithmeticSteps as R
import RationalCheck as Q

module Using (Law : F.Term → F.Term → Set) (match : P.Fits Law) where
  module Products = P.Using Law match
  open With Law
  open Under Law using (argument; substitute; Known; formed)
  open Types.Using Law match using (unique)
  open Products using (products)

  module In (k : Nat) (Γ : Context) (p : Prefix k Γ) (g : Known Γ) where
    private
      left : ∀ {X Y : Set} → Both X Y → X
      left (both x _) = x

    result : ∀ {t A} → Γ J.⊢ t ∶ A → J.Formed Γ A
    result = formed k p g

    first : ∀ {f x A B C} → Γ J.⊢ f ∶ Pi A B → Γ J.⊢ App f x ∶ C → Γ J.⊢ x ∶ A
    first f (J.convert t _ _) = first f t
    first f (J.apply′ u a) = J.convert a (J.Formed.formation (left (J.productParts
      (J.Formed.formation (result f))))) (left (products k Γ p (unique k p u f)))

    atType : ∀ {t u A B} → Γ J.⊢ t ∶ A → Γ J.⊢ u ∶ A → Γ J.⊢ t ∶ B → Γ J.⊢ u ∶ B
    atType t u q = J.convert u (J.Formed.formation (result q)) (unique k p t q)

    module Calls = Roots.Calls Compare Γ first atType
    open Calls public using (Preserves; headStep; operator)
    open Roots.Installed.Types k Γ p

    -- The argument can occur more than once in a dependent result type.
    argStep : ∀ {f x y} → Compare (env Γ) x y → Preserves x y → Preserves (App f x) (App f y)
    argStep c h (J.convert t b q) = J.convert (argStep c h t) b q
    argStep c h t@(J.apply′ {B = B} f x) =
      J.convert (J.apply′ f (h x)) (J.Formed.formation (result t))
        (scoped k Γ p refl (C.reverse (Products.At.fill k Γ p B (recover k Γ p c))))
      where module C = A.Closure Law (env Γ) (placed k)

    module Fold = Calls.Fold {elim} {nat} {zeroN} {succ} (copy elimOK) (copy s)
    open Fold public using (zeroStep; nextStep)

    module Sign = Calls.Sign {placed k R.Steps.abs} {int} {nat} {succ} (copy a) (copy s)

    positive : ∀ x → Preserves (App (placed k R.Steps.abs) (App (placed k Pr.plus) x)) x
    positive = Sign.pos (copy (earlierArrow {A = A.here Q.N} {A.here Q.I} (Roots.old Pr.plusOK)))

    negative : ∀ x → Preserves (App (placed k R.Steps.abs) (App (placed k Pr.minus) x)) (App succ x)
    negative = Sign.neg (copy (earlierArrow {A = A.here Q.N} {A.here Q.I} (Roots.old Pr.minusOK)))

    beta : ∀ {A B t x} → Preserves (App (Lam A B t) x) (t [ x ])
    beta {A} {B} {t} {x} {X} q = given (Agda.Builtin.Sigma.snd (operator q))
      where
        given : ∀ {C} → Γ J.⊢ Lam A B t ∶ C → Γ J.⊢ t [ x ] ∶ X
        given (J.convert l _ _) = given l
        given f@(J.lambda _ _ body) = atType (J.apply′ f arg)
          (substitute (argument k p arg) body) q
          where arg = first f q

open Using A.Equation P.roots public
module Extended = Using L.Law P.Functions.pairs
