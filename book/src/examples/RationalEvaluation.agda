{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RationalEvaluation where

open import FunctionTerms
open import LocalDefinitions using (dropRaised)
open import ScalarInstall using (_⇒_)
open import ResolvedKeyConversion using (up)
open import RationalLiteral using (Signed; nonnegative; negative; magnitude; isOne; valid)
import InterfaceSubstitution as I
import ScalarBranch
open import ArithmeticSteps
open Steps
import RationalCheck as Q
import PreludeRationals as L
open import FunctionTyping using (Assigns; assignParam; weakenP; substitute; _⊢_∶_)
open import FunctionNormalization using (module WithBudget)
open import OctetKeys using (term)
open import PreludeLink using (assignment)
import PreludeDeclarations as P

-- Apply a substituted lambda, extending the same substitution with its argument.
applyOne : ∀ σ {A B t} x → App (sub σ (Lam A B t)) x ↝ sub (consSub x σ) t
applyOne σ {t = t} x = along beta (subSub (single x) (liftS inner σ) (consSub x σ) law t)
  where
    law : ∀ i → sub (single x) (liftS inner σ i) ≡ consSub x σ i
    law zero = refl
    law (suc i) = dropRaised x (σ i)

applyTwo : ∀ σ {A B C D t} x y → App (App (sub σ (Lam A B (Lam C D t))) x) y ↝
  sub (consSub y (consSub x σ)) t
applyTwo σ {A} {B} {C} {D} {t} x y =
  head (applyOne σ {A} {B} {Lam C D t} x) then applyOne (consSub x σ) {C} {D} {t} y

-- Both arguments of the successor branch are unused.
ignore : Term → Term
ignore t = Lam Q.N (up 1 (Q.B ⇒ Q.B)) (Lam (up 1 Q.B) (up 2 Q.B) (up 2 t))

take : ∀ x t → App (fold Q.B Q.no (ignore t)) (App S x) ↝ t
take x t = advance boolRec Q.no (ignore t) x then head beta then
  along beta (ScalarBranch.Calculation.restore t x (App (fold Q.B Q.no (ignore t)) x))

-- Replace only the gcd slot. With var 0 this is the original test.
replace : Term → Sub
replace g = consSub g (λ i → var (suc i))

test : Term → Term
test g = sub (replace g) Q.test

replaceOK : ∀ {g} → Q.Γ ⊢ g ∶ Q.N ⇒ Q.N ⇒ Q.N → Assigns Q.Γ Q.Γ (replace g)
replaceOK x = assignParam (assignment weakenP) x

typed : ∀ {g} → Q.Γ ⊢ g ∶ Q.N ⇒ Q.N ⇒ Q.N → Q.Γ ⊢ test g ∶ up 2 P.testType
typed x = substitute (replaceOK x) Q.checked

original : test (var 0) ≡ Q.test
original = subId (replace (var 0)) (λ { zero → refl ; (suc i) → refl }) Q.test

ask : Term → Term → Term → Term
ask g x y = App (App g x) y

check : Term → Term → Term → Term
check g p q = ask (test g) p q

branch : ∀ g p q → check g p q ↝ App (fold Q.B Q.no (ignore (App one (ask g (App abs p) q)))) q
branch g p q = applyTwo (replace g) {Q.I} {up 1 (Q.N ⇒ Q.B)} {up 1 Q.N} {up 2 Q.B}
  {sub (liftS inner (liftS inner (I.images Q.args))) (Q.Body.inspect 2 (var 6) Q.Body.positive (var 0))} p q

zeroCase : ∀ g p → check g p Z ↝ Q.no
zeroCase g p = branch g p Z then initial boolRec Q.no _

oneOK : Γ ⊢ one ∶ Q.N ⇒ Q.B
oneOK = term (checkAt (Q.N ⇒ Q.B) one) refl

positive : ∀ g → Γ ⊢ g ∶ Q.N ⇒ Q.N ⇒ Q.N → ∀ p k → check g (integer p) (num (suc k)) ↝
  App one (ask g (num (magnitude p)) (num (suc k)))
positive g ok p k = branch g (integer p) (num (suc k)) then take (num k) _ then
  arg Q.B oneOK (head (arg (Q.N ⇒ Q.N) ok (absolute p)))

finish : ∀ g → Γ ⊢ g ∶ Q.N ⇒ Q.N ⇒ Q.N → ∀ p k n → ask g (num (magnitude p)) (num (suc k)) ↝ num n →
  check g (integer p) (num (suc k)) ↝ flag (isOne n)
finish g ok p k n e = positive g ok p k then arg Q.B oneOK e then compare n

module With (g : Term) (okG : Γ ⊢ g ∶ Q.N ⇒ Q.N ⇒ Q.N) (f : L.Arithmetic.Operation)
    (computes : ∀ a k → ask g (num a) (num (suc k)) ↝ num (f a (suc k))) where
  outcome : ∀ p q → check g (integer p) (num q) ↝ flag (L.Arithmetic.accepts f p q)
  outcome p zero = zeroCase g (integer p)
  outcome p (suc k) = finish g okG p k (f (magnitude p) (suc k)) (computes (magnitude p) k)

  agrees : L.Arithmetic.Agrees f → ∀ p q → check g (integer p) (num q) ↝ flag (valid p q)
  agrees ok p q = along (outcome p q) (cong flag (L.Arithmetic.sufficient f ok p q))

-- A function of the correct type can still admit the unreduced pair 2/4.
fake = Lam Q.N (up 1 (Q.N ⇒ Q.N)) (Lam (up 1 Q.N) (up 2 Q.N) (up 2 (num 1)))
wellTyped : Q.Γ ⊢ test fake ∶ up 2 P.testType
wellTyped = typed {fake} (term (WithBudget.replay 6 Q.Γ (Q.N ⇒ Q.N ⇒ Q.N) fake) refl)

module Bad = With fake (term (checkAt (Q.N ⇒ Q.N ⇒ Q.N) fake) refl) L.Arithmetic.alwaysOne (λ a k → head beta then beta)

unreduced : check fake (integer (nonnegative 2)) (num 4) ↝ Q.yes
unreduced = Bad.outcome (nonnegative 2) 4

stillFalse : check fake (integer (negative 0)) Z ↝ Q.no
stillFalse = Bad.outcome (negative 0) 0
