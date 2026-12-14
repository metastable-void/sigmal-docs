{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module EuclidEvaluation where

open import Agda.Builtin.Nat using (_+_)
open import FunctionTerms
open import FunctionTyping using (_⊢_∶_; renameTyped; variable′; skipP; hereP; Assigns; substitute; apply′; weakenP)
open import LocalDefinitions using (dropRaised; pastVar)
open import ScalarInstall using (_⇒_)
open import ScalarBranch using (module Calculation)
open import ResolvedKeyConversion using (up)
open import PreludeLink using (include)
open import ArithmeticSteps using (module Steps; Z; S; num; integer; flag; natRec; fnRec)
open import ArithmeticSteps public using (Γ)
import OctetKeys as O
open import FunctionNormalization using (module WithBudget)
open Steps
open import RationalEvaluation using (ask; applyTwo; module With; test; replace)
open import RationalLiteral using (Signed; nonnegative; negative; valid)
open import Agda.Builtin.Bool using (Bool; true; false)
open import KeyPayloadTyping using (call)
open import NumberDeclarations using (intKey)
import PreludeRationals as L
import ScalarValidity as Flags
import NumericKeys as M
open import WellFounded using (gcd)
import RationalCheck as Q
import ScalarInstall as Base
import BoundedEuclid as B
import EuclidTerm as E
import InterfaceSubstitution as I

N = Q.N
F = E.binary N

-- Weaken the checked term past Int, its two constructors, its eliminator and Rat's site.
ρ : Ren
ρ i = 5 + i
σ : Sub
σ i = ren ρ (I.images E.args i)
term = sub σ E.body

install : ∀ {t} → Base.Γ ⊢ sub (I.images E.args) t ∶ E.binary Base.N → Γ ⊢ sub σ t ∶ F
install {t} p rewrite sym (renSub ρ (I.images E.args) σ (λ _ → refl) t) =
  renameTyped (include 5 Γ {Base.Γ} refl) p

checked : Γ ⊢ term ∶ F
checked = install {E.body} E.checked

private
  numeral : ∀ k → ren ρ (M.numeral k) ≡ num k
  numeral zero = refl
  numeral (suc k) = cong (App S) (numeral k)

natural : ∀ n → Γ ⊢ num n ∶ N
natural n rewrite sym (numeral n) = renameTyped (include 5 Γ {Base.Γ} refl) (Base.number n)

-- Extend the substitution after each pair of beta steps.
push : Sub → Term → Term → Sub
push δ x y = consSub y (consSub x δ)

pair : ∀ δ d A B C t x y →
  ask (sub δ (E.bindTwo d A B C t)) x y ↝ sub (push δ x y) t
pair δ d A B C t x y = applyTwo δ {up d A} {up (suc d) (B ⇒ C)}
  {up (suc d) B} {up (suc (suc d)) C} {t} x y

pick = sub σ E.pick
tick : Term → Term
tick r = fold N r pick

rotate : ∀ r c → App (tick (num r)) (num c) ↝ num (B.tick r c)
rotate r zero = initial natRec (num r) pick
rotate r (suc c) = advance natRec (num r) pick (num c) then
  pair σ 0 E.N E.N E.N (var 1) (num c) _

-- Both counting and subtraction iterate the same step. Only the reset differs.
step : Term → Term
step r = Lam N (up 1 (N ⇒ N)) (Lam (up 1 N) (up 2 N) (App (up 2 (tick r)) (var 0)))

loop : Term → Term → Term
loop k r = fold N k (step r)

spin : ∀ k r x → App (loop k r) (App S x) ↝ App (tick r) (App (loop k r) x)
spin k r x = advance natRec k (step r) x then head beta then
  along beta (cong (λ f → App f (App (loop k r) x)) (Calculation.restore (tick r) x (App (loop k r) x)))

-- Each function whose argument changes has a fixed result type.
natFold : ∀ k {h} → Γ ⊢ h ∶ F → Γ ⊢ fold N (num k) h ∶ N ⇒ N
natFold k h = call (N ⇒ N) (call (F ⇒ N ⇒ N) natRec (natural k)) h

-- Check the helpers with abstract recursors. The same substitution supplies
-- both specializations in the prelude.
loaded : Assigns E.inputs Γ σ
Assigns.typed loaded hereP = fnRec
Assigns.typed loaded (skipP hereP) = natRec
Assigns.typed loaded (skipP (skipP hereP)) = natural 0
Assigns.typed loaded (skipP (skipP (skipP hereP))) = renameTyped (include 5 Γ {Base.Γ} refl) Base.natural
Assigns.equations loaded (pastVar (pastVar (pastVar (pastVar ()))))

pickOK : Γ ⊢ pick ∶ F
pickOK = substitute loaded (O.term (WithBudget.replay 6 E.inputs E.F E.pick) refl)

stepOK : Γ ⊢ step Z ∶ F
stepOK = substitute loaded (O.term (WithBudget.replay 6 E.inputs E.F (E.step 0 E.Z)) refl)

count : ∀ a k → App (loop (num k) (num k)) (num a) ↝ num (B.count a k)
count zero k = initial natRec (num k) (step (num k))
count (suc a) k = spin (num k) (num k) (num a) then
  arg N (natFold k pickOK) (count a k) then rotate k (B.count a k)

minus : ∀ k c → App (loop (num k) Z) (num c) ↝ num (B.minus k c)
minus k zero = initial natRec (num k) (step Z)
minus k (suc c) = spin (num k) Z (num c) then
  arg N (natFold 0 pickOK) (minus k c) then rotate 0 (B.minus k c)

rest : ∀ a k → App (loop (num k) Z) (App (loop (num k) (num k)) (num a)) ↝ num (B.rest a k)
rest a k = arg N (natFold k stepOK) (count a k) then minus k (B.count a k)

run : Nat → Term
run n = App (sub σ E.run) (num n)

runner : Γ ⊢ sub σ E.run ∶ N ⇒ F
runner = substitute loaded (O.term (WithBudget.replay 6 E.inputs (E.N ⇒ E.F) E.run) refl)

stage : Nat → Sub
stage n = push σ (num n) (run n)
arm : Nat → Nat → Nat → Sub
arm n a b = push (stage n) (num a) (num b)

-- The recursor at function type supplies the previous run, with one less step.
next : ∀ n a b → ask (run (suc n)) (num a) (num b) ↝
  App (fold N (num a) (sub (arm n a b) E.positive)) (num b)
next n a b = head (head (advance fnRec (sub σ E.start) (sub σ E.advance) (num n) then
    pair σ 0 E.N E.F E.F (E.bindTwo 2 E.N E.N E.N body) (num n) (run n))) then
    pair (stage n) 2 E.N E.N E.N body (num a) (num b)
  where body = App (E.fold 4 (var 1) E.positive) (var 0)

iterate : ∀ n a b → ask (run n) (num a) (num b) ↝ num (B.run n a b)
iterate zero a b = head (head (initial fnRec (sub σ E.start) (sub σ E.advance))) then
  pair σ 0 E.N E.N E.N (var 1) (num a) (num b)
iterate (suc n) a zero = next n a 0 then initial natRec (num a) (sub (arm n a 0) E.positive)
iterate (suc n) a (suc k) = next n a (suc k) then
  advance natRec (num a) (sub δ E.positive) (num k) then
  pair δ 4 E.N E.N E.N (E.apply (var 4) (var 2) (E.rest 6 (var 3) (var 1))) (num k) _ then
  arg N (call (N ⇒ N) (call F runner (natural n)) (natural (suc k))) (rest a k) then
  iterate n (suc k) (B.rest a k)
  where δ = arm n a (suc k)

bounded : Nat → Nat → Nat
bounded a b = B.run b a b

execute : ∀ a b → ask term (num a) (num b) ↝ num (bounded a b)
execute a b = pair σ 0 E.N E.N E.N (E.apply (App (up 2 E.run) (var 0)) (var 1) (var 0)) (num a) (num b)
  then iterate b a b

computes : ∀ a b → ask term (num a) (num b) ↝ num (gcd a b)
computes a b = along (execute a b) (cong num (B.agrees a b))

module Guard = With term checked gcd (λ a k → computes a (suc k))

-- Replacing the gcd slot gives the same term as adding Rat's site after substitution.
weakened : ren suc L.gcdTerm ≡ term
weakened = renRen suc (λ i → 4 + i) ρ (λ _ → refl) E.term ∙ renSub ρ (I.images E.args) σ (λ _ → refl) E.body

same : ren suc L.body ≡ test term
same = renSub suc (single L.gcdTerm) (replace term) law Q.test
  where
    law : ∀ i → ren suc (single L.gcdTerm i) ≡ replace term i
    law zero = weakened
    law (suc i) = refl

brand : Γ ⊢ up 15 intKey ∶ var 14
brand = renameTyped (include 2 Γ {Q.integers} refl)
  (Assigns.typed Q.installed (skipP (skipP (skipP (skipP hereP)))))

signed : ∀ p → Γ ⊢ integer p ∶ Q.I
signed (nonnegative n) = apply′ (apply′ (variable′ (skipP (skipP (skipP hereP)))) brand) (natural n)
signed (negative n) = apply′ (apply′ (variable′ (skipP (skipP hereP))) brand) (natural n)

output : ∀ b → Γ ⊢ flag b ∶ Q.B
output true = renameTyped (include 5 Γ {Base.Γ} refl) Flags.on
output false = renameTyped (include 5 Γ {Base.Γ} refl) Flags.off

open import TargetEmbedding using (embed; shift)
import RawTerms true as R
import RawTyping true as Raw
import FunctionEmbedding as Embed
import PreludeDeclarations as P

-- Each step is a function-term equation. Identify the exact application in
-- the record checker, including the six intervening binders in Make.
module Installed (f : Term) (ok : L.prefix ⊢ f ∶ up 1 P.testType) where
  module A = L.WithTest f ok
  fn = ren suc f
  runTest : Signed → Nat → Term
  runTest p q = ask fn (integer p) (num q)

  input : ∀ p q → Γ ⊢ runTest p q ∶ Q.B
  input p q = call Q.B (call (N ⇒ Q.B) (renameTyped weakenP ok) (signed p)) (natural q)

  actual : ∀ p q → embed (runTest p q) ≡ R.App (R.App A.predicate (embed (integer p))) (embed (num q))
  actual p q = cong (λ h → R.App (R.App h (embed (integer p))) (embed (num q))) (shift f)

  inputType : ∀ p q → L.new Raw.⊢ embed (runTest p q) ∶ embed Q.B
  inputType p q = Embed.typed {Γ = Γ} (input p q)

  inWitness : R.Term → R.Term
  inWitness h = R.App (R.App (R.ren suc (R.ren suc (R.ren suc (R.ren suc (R.ren suc (R.ren suc h))))))
                    (R.var 1)) (R.var 0)
  endpoint : inWitness (embed fn) ≡ A.atTest
  endpoint = cong inWitness (shift f)

  trace : fn ≡ test term → ∀ p q → runTest p q ↝ flag (valid p q)
  trace eq p q = startAt eq (Guard.agrees (λ _ _ → refl) p q)
    where
      startAt : ∀ {x y} → x ≡ y → ask y (integer p) (num q) ↝ flag (valid p q) →
        ask x (integer p) (num q) ↝ flag (valid p q)
      startAt refl e = e

module Linked = Installed L.body L.bodyOK
open Linked using (runTest; actual; input; inputType; endpoint)

outputType : ∀ b → L.new Raw.⊢ embed (flag b) ∶ embed Q.B
outputType b = Embed.typed {Γ = Γ} (output b)

result : ∀ p q → runTest p q ↝ flag (valid p q)
result = Linked.trace same

negativeHalf : runTest (negative 0) 2 ↝ Q.yes
negativeHalf = result (negative 0) 2
negativeWhole : runTest (negative 1) 2 ↝ Q.no
negativeWhole = result (negative 1) 2
