{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ChangedBinding where

open import Agda.Builtin.Bool using (true)
open import RawTerms true
open import RawConversion true using (Empty; U)
open import RawTyping true using (local; param; env; hereD; hereP; skipD; skipP; renameTyped; weakenD; weakenP; variable′; apply′)
import RawDefinitions true as D
import ArithmeticFunctions as L
import ArithmeticConversion as A
import ArithmeticRoots as Roots
import RationalCheck as Q
open import ArithmeticScope using (module With)
open import ArithmeticSubstitution using (module Under)
open import ArithmeticVariables using (module Payload; module Use)
open import ArithmeticPreservation using (natural; minus; absOK; minusOK)
open import ArithmeticBinders using (module Extended)
open With L.Law using (module J; copy; scoped)
open Extended using (Replacement; replace; unchanged)
open Replacement using (preserves; equation)
open Payload using (Δ; n; carrier; succ; original; lift)
module Here = Extended.In 1 Δ refl (Under.known L.Law Payload.context)

old = Payload.magnitude minus
reduce : Replacement Δ old succ
reduce = replace (scoped 1 Δ refl refl Payload.neg) (Payload.StepsHere.negative n)

-- The predecessor also has type Nat. It fails the comparison.
wrongValue : Replacement Δ old n → Empty
wrongValue r = Payload.wrongBranch (equation r)

-- Bind x = magnitude (NegativeStep n), then y = x. The proof uses both
-- definitions to check Refl Nat y at Eq Nat y (magnitude (NegativeStep n)).
module Alias where
  outerScope = local Δ carrier old
  innerScope = local outerScope (ren suc carrier) (var 0)
  open Use 3 (env innerScope) using (app; same; ordinary)
  up : Term → Term
  up t = ren suc (ren suc t)
  claim = App (App (App (var 6) (up carrier)) (var 0)) (up old)
  proof = App (App (var 5) (up carrier)) (var 0)
  body = Let (ren suc carrier) (var 0) proof
  unit : Term → Term
  unit v = Let carrier v body

  number = lift natural
  value = apply′ (lift absOK) (apply′ (lift minusOK) (variable′ hereP))

  inside : innerScope J.⊢ proof ∶ claim
  inside = J.convert (J.apply′ (J.apply′ (J.variable′ (skipD (skipD (skipP (skipP (skipP hereP)))))) nat) y)
    (J.apply′ (J.apply′ (J.apply′ (J.variable′ (skipD (skipD (skipP (skipP (skipP (skipP hereP))))))) nat) y)
      (copy (renameTyped weakenD (renameTyped weakenD value))))
    (scoped 3 innerScope refl refl
      (app same (ordinary (D.trans (D.unfold D.newest) (D.unfold (D.pastDef D.newest))))))
    where
      nat : innerScope J.⊢ up carrier ∶ U 0
      nat = copy (renameTyped weakenD (renameTyped weakenD number))
      y : innerScope J.⊢ var 0 ∶ up carrier
      y = J.variable′ hereD

  before : Δ J.⊢ unit old ∶ original
  before = J.let′ {B = claim [ var 0 ]} (copy number) (copy value)
    (J.let′ {B = claim} (copy (renameTyped weakenD number)) (J.variable′ hereD) inside)

  change : Replacement Δ (unit old) (unit succ)
  change = Here.Binding.binding unchanged reduce unchanged

  after : Δ J.⊢ unit succ ∶ original
  after = preserves change before

  -- Unfold x in the initializer of y using the old definition of x.
  -- In the same replacement, reduce the outer initializer to S n.
  module Below = Extended.In 2 outerScope refl
    (Under.extend L.Law {1} refl (Under.known L.Law Payload.context) (copy number))

  expanded = Let (ren suc carrier) (ren suc old) proof
  alias : Replacement outerScope body expanded
  alias = Below.Binding.binding unchanged (Here.unfold (copy number) (copy value)) unchanged

  nested : Replacement Δ (unit old) (Let carrier succ expanded)
  nested = Here.Binding.binding unchanged reduce alias

  together : Δ J.⊢ Let carrier succ expanded ∶ original
  together = preserves nested before

-- The same step changes a parameter type and the product that contains it.
-- Leave the inner result annotation alone so that returning p needs conversion.
module Annotations where
  N = A.here Q.N
  updated = App (App (App (var 4) carrier) succ) succ
  goal : Replacement Δ original updated
  goal = Here.application (Here.application unchanged reduce) reduce

  valid = apply′ (apply′ (apply′ (variable′ (skipP (skipP (skipP (skipP hereP)))))
    Alias.number) Alias.value) Alias.value

  result = ren suc original
  signature : Term → Term
  signature T = Pi T result
  identity : Term → Term
  identity T = Lam N (signature T) (Lam T result (var 0))

  module Top = Extended.In 0 A.Δ refl (Under.known L.Law Payload.prior)
  module Inner = Here.Function goal (unchanged {t = result})
  both : Replacement A.Δ (identity original) (identity updated)
  both = Top.Function.function unchanged Inner.product (Inner.function unchanged)

  before : A.Δ J.⊢ identity original ∶ Pi N (signature original)
  before = J.lambda (copy (Roots.old natural)) (J.product (copy valid) raised)
    (J.lambda (copy valid) raised (J.variable′ hereP))
    where
      raised : param Δ original J.⊢ result ∶ U 0
      raised = copy (renameTyped weakenP valid)

  after : A.Δ J.⊢ identity updated ∶ Pi N (signature original)
  after = preserves both before

  bind : Term → Term → Term
  bind T x = Let T (App (App (var 3) carrier) x) (var 0)
  annotated : Replacement Δ (bind original old) (bind updated succ)
  annotated = Here.Binding.binding goal (Here.application unchanged reduce) unchanged

  kept : Δ J.⊢ bind updated succ ∶ original
  kept = preserves annotated (J.let′ {B = result} (copy valid) Payload.before (J.variable′ hereD))
