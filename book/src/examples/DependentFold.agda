{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module DependentFold where

open import Agda.Builtin.Bool using (true)
open import RawTerms true
open import RawConversion true using (U)
import RawDefinitions true as D
open import RawTyping true using (nil; param; param✓; _⊢_∶_; variable′; hereP; skipP;
  Assigns; assignParam; apply′; substitute)
open import RawChecking true using (module ReplayEvidence)
open import RecordChecking using (module Run)
open import RecordReplay using (outcome; rejected)
open import StringKeyAdapter using (module Link)
open import ArithmeticRoots using (signature; run; module In; module Under; old; recursor)

-- Bind Nat, Z, S, the recursor, Eq Nat and Refl Nat in that order.
numbers = param (param (param nil (U 0)) (var 0)) (Pi (var 1) (var 2))
fold = param numbers (signature (var 2) (var 1) (var 0))
equality = param fold (Pi (var 3) (Pi (var 4) (U 0)))
Δ = param equality (Pi (var 4) (App (App (var 1) (var 0)) (var 0)))

-- Inside the outer lambda, n is at position 0.
same : Term → Term → Term
same eq x = App (App eq x) x

motive = Lam (var 6) (U 0) (same (var 3) (var 0))
base = App (var 1) (var 5)
target = same (var 4) (App (var 6) (var 1))
branch : Term → Term
branch t = Lam (var 6) (Pi (same (var 3) (var 0)) target)
  (Lam (same (var 3) (var 0)) target t)
method = branch (App (var 3) (App (var 6) (var 1)))
result = same (var 2) (App (var 4) (var 0))
call : Term → Term → Term
call h x = App (run (var 3) motive base h) x
source : Term → Term
source h = Lam (var 5) result (call h (App (var 4) (var 0)))
claim = Pi (var 5) result

check = Run.replay 8 Δ claim
good = Link.evidence (check (source method)) refl

-- Evidence at k cannot fill an obligation at S k.
bad : outcome (check (source (branch (var 0)))) ≡ rejected
bad = refl

before : Δ ⊢ source method ∶ claim
before = ReplayEvidence.Interface.resultTerm good

reduced = Lam (var 5) result (App (App method (var 0)) (call method (var 0)))
after : Δ ⊢ reduced ∶ claim
after = Under.lambdaBody D.In
  (λ a → In.Fold.nextStep (param✓ (ReplayEvidence.Interface.contextOK good) a) {var 3} {var 6} {var 5} {var 4}
    (variable′ (skipP (skipP (skipP hereP))))
    (variable′ (skipP (skipP (skipP (skipP hereP)))))
    motive base method (var 0)) before

-- Supply the six inputs from the same declarations as the rational client.
import ArithmeticConversion as A
import ArithmeticSteps as R
import ArithmeticPreservation as Pr
import EuclidEvaluation as E
import FunctionTerms as F
import RationalCheck as Q

N = A.here Q.N
σ = consSub (App (var 2) N) (consSub (App (var 3) N) (consSub (A.here (F.var 5))
  (consSub (A.here R.S) (consSub (A.here R.Z) (consSub N var)))))

private
  n = old Pr.natural
  eq = apply′ (variable′ (skipP (skipP (skipP hereP)))) n
  witness = apply′ (variable′ (skipP (skipP hereP))) n
  dataN = assignParam {A = Pi (var 1) (var 2)}
    (assignParam {A = var 0} (assignParam {A = U 0} Link.vacant n) (old (E.natural 0)))
    (old Pr.successorOK)
  withFold = assignParam {A = signature (var 2) (var 1) (var 0)} dataN recursor
  withEq = assignParam {A = Pi (var 3) (Pi (var 4) (U 0))} withFold eq
  actual : Assigns Δ A.Δ σ
  actual = assignParam {A = Pi (var 4) (same (var 1) (var 0))} withEq witness

installedBefore : A.Δ ⊢ sub σ (source method) ∶ sub σ claim
installedBefore = substitute actual before

installedAfter : A.Δ ⊢ sub σ reduced ∶ sub σ claim
installedAfter = substitute actual after

-- Use the fold as a proof argument. Both endpoints must keep the original type.
import ArithmeticInstances as I
import ArithmeticFunctions as L
import ArithmeticVariables as V
import ArithmeticScope as Scope
import ArithmeticSubstitution as Subst
import RawTyping true as T

module Argument where
  module P = V.Payload
  module Fold = I.Dependent 1 P.Δ refl (Subst.Under.known L.Law P.context)
  open Scope.With L.Law using (module J; copy)
  inside = sub (liftS inner σ)
  left = inside (call method (App (var 4) (var 0)))
  right = inside (App (App method (var 0)) (call method (var 0)))
  carrier = inside result
  reflexive = App (var 3) carrier
  original = same (App (var 4) carrier) left

  formed : P.Δ ⊢ carrier ∶ U 0
  formed = apply′ (apply′ (apply′ (variable′ (skipP (skipP (skipP (skipP hereP)))))
    (P.lift Pr.natural)) sn) sn
    where sn = apply′ (P.lift Pr.successorOK) (variable′ hereP)

  start : P.Δ J.⊢ App reflexive left ∶ original
  start = copy (apply′ (apply′ (variable′ (skipP (skipP (skipP hereP)))) formed)
    (T.LambdaParts.term (T.lambdaParts installedBefore)))

  finish : P.Δ J.⊢ App reflexive right ∶ original
  finish = Fold.nextArgument reflexive (inside motive) (inside base) (inside method) (var 0) start

  -- Keep n bound while replacing the proof argument. The result annotation
  -- still mentions the original call twice.
  module S = Subst.Under L.Law
  checked : A.Δ J.⊢ Lam N original (App reflexive left) ∶ Pi N original
  checked = J.lambda (copy (old Pr.natural))
    (J.Formed.formation (S.formed 1 refl (S.known P.context) start)) start

  reducedBody : A.Δ J.⊢ Lam N original (App reflexive right) ∶ Pi N original
  reducedBody = Under.lambdaBody (Scope.With.Compare L.Law)
    (λ a → I.Dependent.nextArgument 1 P.Δ refl (S.extendP {0} refl (S.known P.prior) a)
      reflexive (inside motive) (inside base) (inside method) (var 0)) checked

  -- Give n a local definition and keep its slot in the body.
  module Defined {n} (value : A.Δ J.⊢ n ∶ N) where
    Θ = T.local A.Δ N n
    module Give = I.Caller L.Law
    toLocal = Give.supply N (Give.start 1 Θ refl) (J.variable′ T.hereD)

    bound : A.Δ J.⊢ Let N n (App reflexive left) ∶ (original [ n ])
    bound = J.let′ {B = original} (copy (old Pr.natural)) value (S.substitute toLocal start)

    reducedLocal : A.Δ J.⊢ Let N n (App reflexive right) ∶ (original [ n ])
    reducedLocal = Under.letBody (Scope.With.Compare L.Law)
      (λ a → I.Dependent.nextArgument 1 Θ refl (S.extend {0} refl (S.known P.prior) a)
        reflexive (inside motive) (inside base) (inside method) (var 0)) bound
