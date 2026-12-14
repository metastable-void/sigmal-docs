{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module PreludeRationals where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Nat using (_+_)
open import Agda.Builtin.Maybe using (just)
open import RawTerms true
open import RawTyping true using (Context; nil; param; local; Valid; param✓; local✓; Assigns; assignParam;
  underP; underD; renameTyped; weakenP; substitute; _⊢_∶_)
open import TargetEmbedding using (embed)
open import FunctionNormalization using (module WithBudget)
open import FunctionChecking using (module ReplayEvidence)
open import PreludeExports using (before; earlier; shift; module Standard; module R)
import FunctionTerms as F
import FunctionEmbedding as E
import FunctionTyping as T
import FunctionConversion as C
import OctetKeys as O
import PreludeDeclarations as P
import RationalCheck as Q
import ScalarInstall as Base
import EuclidTerm as G
open import FamilyBranches using (identity)
open import PreludeLink using (include; assignment)
open import ResolvedKeyConversion using (up)

-- Only the Int eliminator extends the integer context. The definition
-- of gcd already checks before Int, its constructors or Rat exist.
prefix = T.param Q.integers (F.sub Q.σ Q.type)
gcdTerm = F.ren (λ i → 4 + i) G.term
gcdChecked : prefix T.⊢ gcdTerm ∶ Q.gcdType
gcdChecked = T.renameTyped (include 4 prefix {Base.Γ} refl) G.checked
supply : T.Assigns Q.Γ prefix (F.single gcdTerm)
supply = T.assignParam (assignment identity) gcdChecked
body = F.sub (F.single gcdTerm) Q.test
bodyOK : prefix T.⊢ body ∶ up 1 P.testType
bodyOK = T.substitute supply Q.checked

old = E.context (T.param (T.param Q.integers (F.var 17)) (F.ren F.suc P.testType))
new = param (E.context prefix) (var 18)
site = O.evidence (WithBudget.replay 6 prefix (C.U 0) (F.var 18)) refl
formed : Valid new
formed = param✓ (E.valid {Γ = prefix} (ReplayEvidence.Interface.contextOK site))
  (E.typed {Γ = prefix} (ReplayEvidence.Interface.resultTerm site))

module WithTest (test : F.Term) (testOK : prefix T.⊢ test ∶ up 1 P.testType) where
  predicate = ren suc (embed test)
  σ = consSub predicate (liftS inner (shift 1))
  install : Assigns old new σ
  install = assignParam (underP (var 17) (earlier 1 (E.context prefix) refl))
    (renameTyped weakenP (E.typed {Γ = prefix} testOK))

  -- Keep each subsequent declaration and substitute in both its type and its body.
  move : Nat → Sub
  move zero = σ
  move (suc k) = liftS inner (move k)

  target : Nat → Context → Context
  target zero _ = new
  target (suc k) nil = nil
  target (suc k) (param Γ A) = param (target k Γ) (sub (move k) A)
  target (suc k) (local Γ A v) = local (target k Γ) (sub (move k) A) (sub (move k) v)

  assign : ∀ k Γ → before k Γ ≡ just old → Assigns Γ (target k Γ) (move k)
  assign zero Γ refl = install
  assign (suc k) (param Γ A) eq = underP A (assign k Γ eq)
  assign (suc k) (local Γ A v) eq = underD A v (assign k Γ eq)

  preserveContext : ∀ k Γ → before k Γ ≡ just old → Valid Γ → Valid (target k Γ)
  preserveContext zero Γ eq h = formed
  preserveContext (suc k) (param Γ A) eq (param✓ h p) =
    param✓ (preserveContext k Γ eq h) (substitute (assign k Γ eq) p)
  preserveContext (suc k) (local Γ A v) eq (local✓ h p q) =
    local✓ (preserveContext k Γ eq h) (substitute (assign k Γ eq) p) (substitute (assign k Γ eq) q)

  -- Eq, Refl, Rat and Make precede the 29 later declarations.
  open Standard using (module A; module Result)
  Δ = target 33 A.dst
  envOK : Valid Δ
  envOK = preserveContext 33 A.dst refl A.valid

  prelude = sub (move 33) Result.prelude
  exports : Δ ⊢ prelude ∶ R.row
  exports = substitute (assign 33 A.dst refl) Result.valid

  -- Check the witness in Make's type, under its brand, p and q.
  witness : Term → Term
  witness (Pi _ (Pi _ (Pi _ (Pi h _)))) = h
  witness _ = var 0

  open import Agda.Builtin.Sigma using (fst)
  open import ScalarInstall using (lastType)
  makeType = sub (move 3) (embed (lastType (fst P.numberContext)))
  -- Shift past Eq, Refl and Rat, then the brand, p and q.
  atTest = App (App (move 6 6) (var 1)) (var 0)
  required : witness makeType ≡ App (App (App (var 5) (embed (up 6 Q.B))) atTest) (embed (up 6 Q.yes))
  required = refl

open WithTest body bodyOK public

-- What an implementation must preserve for the rational validity test.
module Arithmetic where
  open import FunctionConversion using (Empty)
  open import Agda.Builtin.Bool using (Bool; true; false)
  open import WellFounded using (gcd)
  open import RationalLiteral using (Signed; nonnegative; negative; isOne; valid;
    Canonical; valid-sound; valid-complete) renaming (magnitude to absolute)

  Operation = Nat → Nat → Nat
  accepts : Operation → Signed → Nat → Bool
  accepts g p zero = false
  accepts g p q@(suc _) = isOne (g (absolute p) q)

  -- Every magnitude can be supplied by a nonnegative numerator.
  Agrees : Operation → Set
  Agrees g = ∀ n k → isOne (g n (suc k)) ≡ isOne (gcd n (suc k))

  necessary : ∀ g → (∀ p q → accepts g p q ≡ valid p q) → Agrees g
  necessary g eq n k = eq (nonnegative n) (suc k)

  sufficient : ∀ g → Agrees g → ∀ p q → accepts g p q ≡ valid p q
  sufficient g ok p zero = refl
  sufficient g ok p (suc k) = ok (absolute p) k

  only-reduced : ∀ g → Agrees g → ∀ p q → accepts g p q ≡ true → Canonical p q
  only-reduced g ok p q h = valid-sound p q (sym (sufficient g ok p q) ∙ h)

  accepts-reduced : ∀ g → Agrees g → ∀ p q → Canonical p q → accepts g p q ≡ true
  accepts-reduced g ok p q h = sufficient g ok p q ∙ valid-complete p q h

  zero-denominator : ∀ g p → accepts g p zero ≡ true → Empty
  zero-denominator g p ()

  negative-step : ∀ g n k → accepts g (negative n) (suc k) ≡ isOne (g (suc n) (suc k))
  negative-step g n k = refl

  -- A well-typed constant function accepts 2/4. The real gcd rejects it.
  alwaysOne : Operation
  alwaysOne _ _ = 1
  spurious : accepts alwaysOne (nonnegative 2) 4 ≡ true
  spurious = refl
  disagrees : Agrees alwaysOne → Empty
  disagrees ok with ok 2 3
  ... | ()

  minusHalf : accepts gcd (negative 0) 2 ≡ true
  minusHalf = refl
