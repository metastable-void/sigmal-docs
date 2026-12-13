{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module LocalUnfolding where

open import Agda.Builtin.Nat using (_+_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import FunctionTerms
open import FunctionConversion using (U)
open import LocalDefinitions using (Env; empty; assume; define; Body; newest; pastVar; pastDef; asRenaming)
open import FunctionTyping using
  (Reduce; fromBody; betaR; letR; piDomain; piResult; lamDomain; lamResult; lamBody;
   function; operand; letType; letValue; insideLet)
open import WellFounded using (_≤_; _<_; z≤; s≤; reflexive; transitive; Acc; intro; accessible)

Weights = Nat → Nat

push : Nat → Weights → Weights
push n w zero = n
push n w (suc i) = w i

weight : Weights → Term → Nat
weight w (var i) = w i
weight w (U _) = 1
weight w (node (constant _) end) = 1
weight w (Pi A B) = suc (weight w A + weight (push 1 w) B)
weight w (Lam A B t) = suc (weight w A + (weight (push 1 w) B + weight (push 1 w) t))
weight w (App f a) = suc (weight w f + weight w a)
weight w (Let A v t) = suc (weight w A + (weight w v + weight (push (suc (weight w v)) w) t))

weights : Env → Weights
weights empty = λ _ → 1
weights (assume Γ) = push 1 (weights Γ)
weights (define Γ v) = push (suc (weight (weights Γ) v)) (weights Γ)

weaker : ∀ n → n ≤ suc n
weaker zero = z≤
weaker (suc n) = s≤ (weaker n)

prefixBound : ∀ a b → b ≤ (a + b)
prefixBound zero b = reflexive b
prefixBound (suc a) b = transitive (prefixBound a b) (weaker (a + b))

sumBound : ∀ {a b c d} → a ≤ c → b ≤ d → (a + b) ≤ (c + d)
sumBound {c = c} z≤ q = transitive q (prefixBound c _)
sumBound (s≤ p) q = s≤ (sumBound p q)

plusZero : ∀ n → n + 0 ≡ n
plusZero zero = refl
plusZero (suc n) = cong suc (plusZero n)

plusSuccessor : ∀ a b → a + suc b ≡ suc (a + b)
plusSuccessor zero b = refl
plusSuccessor (suc a) b = cong suc (plusSuccessor a b)

rightStrict : ∀ a {b c} → b < c → (a + b) < (a + c)
rightStrict a {b} p rewrite sym (plusSuccessor a b) = sumBound (reflexive a) p

-- A renaming can weaken every referenced variable's weight. The let case also
-- accounts for the induced change in the weight of its newest variable.
under : ∀ {ρ w w′ n n′} → n′ ≤ n → (∀ i → w′ (ρ i) ≤ w i) →
        ∀ i → push n′ w′ (liftR inner ρ i) ≤ push n w i
under p law zero = p
under p law (suc i) = law i

renamedBound : ∀ t ρ w w′ → (∀ i → w′ (ρ i) ≤ w i) → weight w′ (ren ρ t) ≤ weight w t
renamedBound (var i) ρ w w′ law = law i
renamedBound (U _) ρ w w′ law = reflexive 1
renamedBound (node (constant _) end) ρ w w′ law = reflexive 1
renamedBound (Pi A B) ρ w w′ law = s≤ (sumBound (renamedBound A ρ w w′ law)
  (renamedBound B (liftR inner ρ) _ _ (under (reflexive 1) law)))
renamedBound (Lam A B t) ρ w w′ law = s≤ (sumBound (renamedBound A ρ w w′ law)
  (sumBound (renamedBound B (liftR inner ρ) _ _ (under (reflexive 1) law))
            (renamedBound t (liftR inner ρ) _ _ (under (reflexive 1) law))))
renamedBound (App f a) ρ w w′ law = s≤ (sumBound (renamedBound f ρ w w′ law) (renamedBound a ρ w w′ law))
renamedBound (Let A v t) ρ w w′ law = s≤ (sumBound (renamedBound A ρ w w′ law)
  (sumBound valueBound (renamedBound t (liftR inner ρ) _ _ (under (s≤ valueBound) law))))
  where valueBound = renamedBound v ρ w w′ law

-- Shifting an initializer past a new binding leaves its earlier variables in scope.
shiftBound : ∀ t w n → weight (push n w) (ren suc t) ≤ weight w t
shiftBound t w n = renamedBound t suc w (push n w) (λ i → reflexive (w i))

bodySmaller : ∀ {Γ i t} → Body Γ i t → weight (weights Γ) t < weights Γ i
bodySmaller (newest {Γ} {v}) = s≤ (shiftBound v (weights Γ) _)
bodySmaller (pastVar {Γ} {v = v} p) = transitive (s≤ (shiftBound v (weights Γ) 1)) (bodySmaller p)
bodySmaller (pastDef {Γ} {v = v} p) = transitive (s≤ (shiftBound v (weights Γ) _)) (bodySmaller p)

bodyBound : ∀ t w {m n} → m ≤ n → weight (push m w) t ≤ weight (push n w) t
bodyBound t w {m} {n} p = transport (cong (weight (push m w)) identity)
  (renamedBound t (λ i → i) (push n w) (push m w) law)
  where
    transport : ∀ {a b c} → a ≡ b → a ≤ c → b ≤ c
    transport refl q = q

    identity : ren (λ i → i) t ≡ t
    identity = sym (asRenaming (λ i → i) t) ∙ subId var (λ _ → refl) t

    law : ∀ i → push m w i ≤ push n w i
    law zero = p
    law (suc i) = reflexive (w i)

data Cause : Set where lookup contraction : Cause

cause : ∀ {Γ t u} → Reduce Γ t u → Cause
cause (fromBody _) = lookup
cause betaR = contraction
cause letR = contraction
cause (piDomain r) = cause r
cause (piResult r) = cause r
cause (lamDomain r) = cause r
cause (lamResult r) = cause r
cause (lamBody r) = cause r
cause (function r) = cause r
cause (operand r) = cause r
cause (letType r) = cause r
cause (letValue r) = cause r
cause (insideLet r) = cause r

leftStrict : ∀ {a b c d} → a < c → b ≤ d → (a + b) < (c + d)
leftStrict p q = sumBound p q

lookupDecreases : ∀ {Γ t u} (r : Reduce Γ t u) → cause r ≡ lookup →
                  weight (weights Γ) u < weight (weights Γ) t
lookupDecreases (fromBody p) _ = bodySmaller p
lookupDecreases betaR ()
lookupDecreases letR ()
lookupDecreases (piDomain r) eq = s≤ (leftStrict (lookupDecreases r eq) (reflexive _))
lookupDecreases (piResult r) eq = s≤ (rightStrict _ (lookupDecreases r eq))
lookupDecreases (lamDomain r) eq = s≤ (leftStrict (lookupDecreases r eq) (reflexive _))
lookupDecreases {Γ} (lamResult {A} r) eq = s≤ (rightStrict (weight (weights Γ) A)
  (leftStrict (lookupDecreases r eq) (reflexive _)))
lookupDecreases {Γ} (lamBody {A} {B} r) eq = s≤ (rightStrict (weight (weights Γ) A)
  (rightStrict (weight (weights (assume Γ)) B) (lookupDecreases r eq)))
lookupDecreases (function r) eq = s≤ (leftStrict (lookupDecreases r eq) (reflexive _))
lookupDecreases (operand r) eq = s≤ (rightStrict _ (lookupDecreases r eq))
lookupDecreases (letType r) eq = s≤ (leftStrict (lookupDecreases r eq) (reflexive _))
lookupDecreases {Γ} (letValue {A} {t = t} r) eq = s≤ (rightStrict (weight (weights Γ) A)
  (leftStrict smaller (bodyBound t (weights Γ) (s≤ (transitive (weaker _) smaller)))))
  where smaller = lookupDecreases r eq
lookupDecreases {Γ} (insideLet {A} {v} r) eq = s≤ (rightStrict (weight (weights Γ) A)
  (rightStrict (weight (weights Γ) v) (lookupDecreases r eq)))

UnfoldsTo : Env → Term → Term → Set
UnfoldsTo Γ u t = Σ (Reduce Γ t u) (λ r → cause r ≡ lookup)

unfoldingTerminates : ∀ Γ t → Acc (UnfoldsTo Γ) t
unfoldingTerminates Γ t = descend t (accessible (weight (weights Γ) t))
  where
    descend : ∀ t → Acc _<_ (weight (weights Γ) t) → Acc (UnfoldsTo Γ) t
    descend t (intro _ next) = intro t (λ { u (r , eq) →
      descend u (next (weight (weights Γ) u) (lookupDecreases r eq)) })

-- The local type is used in both the domain and codomain of the product.
module UsedTwice where
  Γ = define (assume empty) (var 0)

  before after : Term
  before = Let (U 0) (var 0) (Pi (var 0) (var 1))
  after  = Let (U 0) (var 1) (Pi (var 0) (var 1))

  change : UnfoldsTo Γ after before
  change = letValue (fromBody newest) , refl

  beforeWeight : weight (weights Γ) before ≡ 11
  beforeWeight = refl

  afterWeight : weight (weights Γ) after ≡ 8
  afterWeight = refl
