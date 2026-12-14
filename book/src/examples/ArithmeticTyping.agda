{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ArithmeticTyping where

import Agda.Builtin.Sigma
open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Nat using (_+_)
open import RawTerms true
open import RawTyping true using (Context; env; Valid)
import ArithmeticSpines as Spines
open import ArithmeticScope using (Prefix; placed; module With)
open import ArithmeticSubstitution using (module Under)
import ArithmeticProducts as P
open import ArithmeticSeparation using (Spine; named; annotated; appliedTo)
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
  open Under Law using (argument; substitute)

  module In (k : Nat) (Γ : Context) (p : Prefix k Γ) (g : Valid Γ) where
    open Spines.Using.In Law match k Γ p g public
    module Calls = Roots.Calls Compare Γ Spine appliedTo first atType
    open Calls public using (Preserves; headStep; operator)
    open Roots.Installed.Types k Γ p g

    -- The argument can occur more than once in a dependent result type.
    argStep : ∀ {f x y} → Compare (env Γ) x y → Preserves x y → Preserves (App f x) (App f y)
    argStep c h (J.convert t b q) = J.convert (argStep c h t) b q
    argStep c h t@(J.apply′ {B = B} f x) =
      J.convert (J.apply′ f (h x)) (J.Formed.formation (result t))
        (scoped k Γ p refl (C.reverse (Products.At.fill k Γ p B (recover k Γ p c))))
      where module C = A.Closure Law (env Γ) (placed k)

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

open Using A.Equation P.roots public
module Extended = Using L.Law P.Functions.pairs
