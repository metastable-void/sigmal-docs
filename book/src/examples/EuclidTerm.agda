{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module EuclidTerm where

open import FunctionTerms
open import FunctionConversion using (U)
open import FunctionTyping using (nil; _⊢_∶_)
open import ScalarInstall using (_⇒_)
open import KeyedElimination using (extend)
open import ResolvedKeyConversion using (up)
import InterfaceSubstitution as I
import ScalarInstall as Base
import NumericKeys as M
import OctetKeys as O

-- Nat, Zero and the Nat recursor at two constant motives.
binary : Term → Term
binary n = n ⇒ n ⇒ n

recType : Term → Term → Term
recType n t = t ⇒ (n ⇒ t ⇒ t) ⇒ n ⇒ t

inputs = extend nil (U 0 ∷ var 0 ∷ recType (var 1) (var 1) ∷
  recType (var 2) (binary (var 2)) ∷ [])
N = var 3
Z = var 2
F = binary N

-- In a scope with d more binders, build the two-argument branch or function.
bindTwo : Nat → Term → Term → Term → Term → Term
bindTwo d A B C t = Lam (up d A) (up (suc d) (B ⇒ C))
  (Lam (up (suc d) B) (up (suc (suc d)) C) t)

apply : Term → Term → Term → Term
apply f x y = App (App f x) y

fold : Nat → Term → Term → Term
fold d = apply (var (suc d))

-- Inspect the current count, returning the predecessor or the reset value.
pick = bindTwo 0 N N N (var 1)
step : Nat → Term → Term
step d reset = bindTwo d N N N
  (App (fold (suc (suc d)) (up 2 reset) (up (suc (suc d)) pick)) (var 0))

-- In the positive branch a is at 3, b at 2 and its predecessor k at 1.
rest : Nat → Term → Term → Term
rest d a k = App (fold d k (step d (up d Z))) (App (fold d k (step d k)) a)

start = bindTwo 0 N N N (var 1)
positive = bindTwo 4 N N N (apply (var 4) (var 2) (rest 6 (var 3) (var 1)))
advance = bindTwo 0 N F F (bindTwo 2 N N N (App (fold 4 (var 1) positive) (var 0)))
run = apply (var 0) start advance
body = bindTwo 0 N N N (apply (App (up 2 run) (var 0)) (var 1) (var 0))

-- No signed type, rational test or gcd parameter is in scope here.
recAt : Term → Term
recAt T = App (var 0) (Lam Base.N (U 0) (ren suc T))
args = recAt (binary Base.N) ∷ recAt Base.N ∷ M.numeral 0 ∷ Base.N ∷ []
term = sub (I.images args) body
checked : Base.Γ ⊢ term ∶ binary Base.N
checked = O.obtain (I.replay 6 inputs Base.Γ F body args) refl
