{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module DependentFold where

open import Agda.Builtin.Bool using (true)
open import RawTerms true
open import RawConversion true using (U)
open import RawTyping true using (nil; param; _⊢_∶_; variable′; hereP; skipP;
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
after = Under.lambdaBody (ReplayEvidence.Interface.contextOK good)
  (λ g → In.Fold.nextStep g {var 3} {var 6} {var 5} {var 4}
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
