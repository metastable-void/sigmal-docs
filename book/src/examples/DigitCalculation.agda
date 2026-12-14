{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module DigitCalculation where

open import Agda.Builtin.Maybe using (Maybe; just)
open import Agda.Builtin.Unit using (tt)
open import FunctionTerms
open import FunctionConversion using (_⇒_; beta; stay)
open import LocalDefinitions using (dropRaised)
open import FamilyConstructors using (Result; ready)
open import JointLevelComparison using (left; right)
open import OctetEncoding using (low; high; increase)
open import DigitCases
open import KeyPayloadTyping using (under)
import InterfaceSubstitution as I

-- Supply the derived eliminator at the same A used by the constructor.
fill : Nat → Nat → Term → Term → Term → Sub
fill w v f g x = I.images (App (var 0) (type w) ∷ x ∷ g ∷ f ∷ type v ∷ type w ∷
                          var 8 ∷ var 9 ∷ var 10 ∷ [])

infix 4 _↝_
infixr 5 _then_
data _↝_ : Term → Term → Set where
  first : ∀ w v f g x {r} → Check.run (input 6) arms ≡ ready (just r) →
          sub (fill w v f g x) (call 6) ↝ sub (fill w v f g x) r
  second : ∀ w v f g x {r} → Check.run (input 5) arms ≡ ready (just r) →
           sub (fill w v f g x) (call 5) ↝ sub (fill w v f g x) r
  ordinary : ∀ {x y} → x ⇒ y → x ↝ y
  function : ∀ {f g x} → f ↝ g → App f x ↝ App g x
  argument : ∀ {f x y} → x ↝ y → App f x ↝ App f y
  _then_ : ∀ {x y z} → x ↝ y → y ↝ z → x ↝ z

atL : ∀ w v f g x → App (choose w v f g) (App (L w) x) ↝ App f x
atL w v f g x = first w v f g x {App (var 3) (var 1)} onLow

atH : ∀ w v f g x → App (choose w v f g) (App (H w) x) ↝ App g x
atH w v f g x = second w v f g x {App (var 2) (var 1)} onHigh

contract : ∀ {A B} t x {v} → t [ x ] ≡ v → App (Lam A B t) x ↝ v
contract t x refl = ordinary (beta (stay t) (stay x))

apply : ∀ w v f g x → App (compose w v f g) x ↝ App f (App g x)
apply w v f g x = contract _ x
  (cong₂ App (dropRaised x f) (cong (λ q → App q x) (dropRaised x g)))

resume : ∀ w f g → continueWith w f [ g ] ≡ compose w (suc (suc w)) f g
resume w f g = build (dropRaised g (type w)) (under g (type (suc (suc w)))) (under g f)
  where
  build : ∀ {a b c a′ b′ c′} → a ≡ a′ → b ≡ b′ → c ≡ c′ →
          Lam a b (App c (App (ren suc g) (var 0))) ≡ Lam a′ b′ (App c′ (App (ren suc g) (var 0)))
  build refl refl refl = refl

layer : ∀ w g → App (grow w) g ↝
  choose w (suc (suc w))
    (compose w (suc (suc w)) (L (suc w)) g)
    (compose w (suc (suc w)) (addHigh w) g)
layer w g = contract _ g
  (cong₂ App (cong₂ App (dropRaised g (cases w (suc (suc w)))) (resume w (L (suc w)) g))
             (resume w (addHigh w) g))

bottom : ∀ w x → App (keepLow w) (literal (suc w) x) ↝ literal w (low w x)
bottom w (left x) = atL w w (identity w) (identity w) (literal w x) then
                    contract (var 0) (literal w x) refl
bottom w (right x) = atH w w (identity w) (identity w) (literal w x) then
                     contract (var 0) (literal w x) refl

top : ∀ w x → App (addHigh w) (literal (suc w) x) ↝ literal (suc (suc w)) (high w x)
top w (left x) =
  atL w (suc (suc w)) (compose w (suc (suc w)) (L (suc w)) (H w))
      (compose w (suc (suc w)) (H (suc w)) (L w)) (literal w x) then
  apply w (suc (suc w)) (L (suc w)) (H w) (literal w x)
top w (right x) =
  atH w (suc (suc w)) (compose w (suc (suc w)) (L (suc w)) (H w))
      (compose w (suc (suc w)) (H (suc w)) (L w)) (literal w x) then
  apply w (suc (suc w)) (H (suc w)) (L w) (literal w x)

more : ∀ w x → App (increment w) (literal w x) ↝ literal (suc w) (increase w x)
more zero tt = ordinary (stay (literal 1 (right tt)))
more (suc w) (left x) =
  function (layer w (increment w)) then
  atL w (suc (suc w)) (compose w (suc (suc w)) (L (suc w)) (increment w))
      (compose w (suc (suc w)) (addHigh w) (increment w)) (literal w x) then
  apply w (suc (suc w)) (L (suc w)) (increment w) (literal w x) then
  argument (more w x)
more (suc w) (right x) =
  function (layer w (increment w)) then
  atH w (suc (suc w)) (compose w (suc (suc w)) (L (suc w)) (increment w))
      (compose w (suc (suc w)) (addHigh w) (increment w)) (literal w x) then
  apply w (suc (suc w)) (addHigh w) (increment w) (literal w x) then
  argument (more w x) then top w (increase w x)

step : ∀ w x → App (bump w) (literal w x) ↝ literal w (low w (increase w x))
step w x = apply w w (keepLow w) (increment w) (literal w x) then argument (more w x) then bottom w (increase w x)
