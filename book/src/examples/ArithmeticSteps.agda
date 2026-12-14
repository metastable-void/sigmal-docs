{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ArithmeticSteps where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Maybe using (Maybe; just)
open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import LocalDefinitions using (dropRaised)
open import ScalarInstall using (_⇒_)
open import FunctionTerms
open import FunctionConversion using (U)
open import FamilyConstructors using (Result; ready)
open import NullaryProfile using (family)
open import NumberDeclarations using (natKey; intKey)
open import ResolvedKeyConversion using (up)
open import RationalLiteral using (Signed; nonnegative; negative; magnitude; isOne)
import RationalCheck as Q
import NumericKeys as M
import InterfaceSubstitution as I
import ScalarBranch as NatCase

-- The signed eliminator needs S and the payload n in the caller's scope.
module Sign where
  open M.K.D using (keyed)
  locals = Pi (var 3) (var 4) ∷ var 4 ∷ []
  ps = var 6 ∷ []
  motive = Lam (App (var 4) (var 6)) (U 0) (var 6)
  keep = Lam (var 5) (var 6) (var 0)
  increase = Lam (var 5) (var 6) (App (var 2) (var 0))
  arms = keyed (fst Q.neg) increase ∷ keyed (fst Q.pos) keep ∷ []
  module C = Q.H.Client locals ps
  module Test = M.Steps.Run 6 Q.prefix (family 2) 1 Q.cs 0 locals ps motive []
  order : Σ (M.K.Ordered Q.cs arms) λ o → M.K.align Q.cs arms ≡ ready o
  order = _ , refl
  call : Term → Term
  call v = C.Call.term motive [] v (M.K.arguments (fst order))
  pos = App (App (var 3) (var 6)) (var 0)
  neg = App (App (var 2) (var 6)) (var 0)

  plus = Test.run pos arms
  minus = Test.run neg arms
  same : plus ≡ ready (just (App (ren suc keep) (var 1)))
  same = refl
  more : minus ≡ ready (just (App (ren suc increase) (var 1)))
  more = refl

-- The slots refer to RationalCheck.Γ. Only slot zero depends on the choice of gcd.
Z = App (var 7) (up 15 natKey)
S = Q.next
num : Nat → Term
num zero = Z
num (suc n) = App S (num n)

integer : Signed → Term
integer (nonnegative n) = App (App (var 3) (up 15 intKey)) (num n)
integer (negative n) = App (App (var 2) (up 15 intKey)) (num n)

flag : Bool → Term
flag true = Q.yes
flag false = Q.no

module F = NatCase.Fold
natArgs : Term → Term → Term → Term → Sub
natArgs T z h p = I.images (var 5 ∷ p ∷ h ∷ z ∷ T ∷ var 6 ∷ var 7 ∷ var 8 ∷ up 15 natKey ∷ var 14 ∷ [])
signArgs : Term → Sub
signArgs x = I.images (var 1 ∷ x ∷ S ∷ var 2 ∷ var 3 ∷ var 4 ∷ Q.N ∷ up 15 intKey ∷ var 14 ∷ [])

module By (a b c d : Result (Maybe Term))
          (z-ok : a ≡ ready (just (var 3))) (s-ok : b ≡ ready (just F.body))
          (pos-ok : c ≡ ready (just (App (ren suc Sign.keep) (var 1))))
          (neg-ok : d ≡ ready (just (App (ren suc Sign.increase) (var 1)))) where
  infix 4 _↝_
  infixr 5 _then_
  data _↝_ : Term → Term → Set where
    atZero : ∀ T z h {r} → a ≡ ready (just r) →
      sub (natArgs T z h Z) (F.call F.z) ↝ sub (natArgs T z h Z) r
    atNext : ∀ T z h p {r} → b ≡ ready (just r) →
      sub (natArgs T z h p) (F.call F.s) ↝ sub (natArgs T z h p) r
    atPos : ∀ p {r} → c ≡ ready (just r) →
      sub (signArgs p) (Sign.call Sign.pos) ↝ sub (signArgs p) r
    atNeg : ∀ p {r} → d ≡ ready (just r) →
      sub (signArgs p) (Sign.call Sign.neg) ↝ sub (signArgs p) r
    beta : ∀ {A B t x} → App (Lam A B t) x ↝ (t [ x ])
    head : ∀ {f g x} → f ↝ g → App f x ↝ App g x
    arg : ∀ {f x y} → x ↝ y → App f x ↝ App f y
    _then_ : ∀ {x y z} → x ↝ y → y ↝ z → x ↝ z

  fold : Term → Term → Term → Term
  fold T z h = App (App (App (var 5) (Lam Q.N (U 0) (ren suc T))) z) h

  initial : ∀ T z h → App (fold T z h) Z ↝ z
  initial T z h = atZero T z h z-ok

  advance : ∀ T z h p → App (fold T z h) (App S p) ↝ App (App h p) (App (fold T z h) p)
  advance T z h p = atNext T z h p s-ok

  installed = sub (I.images Q.args)
  abs = installed Q.Body.magnitude
  one = installed Q.Body.isOne

  absolute : ∀ p → App abs (integer p) ↝ num (magnitude p)
  absolute (nonnegative n) = atPos (num n) pos-ok then beta
  absolute (negative n) = atNeg (num n) neg-ok then beta

  along : ∀ {t u v} → t ↝ u → u ≡ v → t ↝ v
  along d refl = d

  noStep = Lam Q.N (up 1 (Q.B ⇒ Q.B)) (Lam (up 1 Q.B) (up 2 Q.B) (up 2 Q.no))

  oneStep = Lam Q.N (up 1 (Q.B ⇒ Q.B)) (Lam (up 1 Q.B) (up 2 Q.B)
    (App (up 2 (fold Q.B Q.yes noStep)) (var 1)))

  successor : ∀ n → App one (App S n) ↝ App (fold Q.B Q.yes noStep) n
  successor n = beta then advance Q.B Q.no oneStep n then head beta then
    along beta (cong (App (fold Q.B Q.yes noStep)) (dropRaised (App (fold Q.B Q.no oneStep) n) n))

  compare : ∀ n → App one (num n) ↝ flag (isOne n)
  compare zero = beta then initial Q.B Q.no oneStep
  compare (suc zero) = successor Z then initial Q.B Q.yes noStep
  compare (suc (suc n)) = successor (num (suc n)) then advance Q.B Q.yes noStep (num n) then head beta then beta

module Steps = By F.first F.more Sign.plus Sign.minus
  F.atZero F.atNext Sign.same Sign.more
