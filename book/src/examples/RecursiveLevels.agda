{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecursiveLevels where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import FunctionTerms using (_≡_; refl; cong; sym; _∙_)
open import NaturalNormalForms using (empty; extend; nat; here; there; Normal)
open import NaturalEvaluation using (Term; var; lam; app; bind; z; s; recN)
open import NaturalConversion using (_≈_; chain; flip; numeral; instantiate; walk; names)
import NaturalConversion as C
import NaturalNormalForms as N
open import OpenNaturalConversion using (readNormal; unique; normalize; result; renameEq; parameter;
  stuckFunction; identity)
import LevelModel as L

-- Only n is in scope. The input is the whole body level, including the
-- successor when the codomain of the product is a universe.
Γ = extend empty nat
Index = Term Γ nat

data Level : Set where
  finite : Nat → Level
  omega : Level
  supNat : Index → Level

-- This successor is inside the supremum.
step : Level → Level
step (finite k) = finite (suc k)
step omega = omega
step (supNat t) = supNat (s t)

private
  scan : Index → Level
  scan z = finite 0
  scan (s t) = step (scan t)
  scan (var here) = omega
  scan t = supNat t

level : Index → Level
level t with normalize t
... | result v _ = scan (readNormal v)

normal : ∀ {t} (v : Normal Γ nat) → t ≈ readNormal v → level t ≡ scan (readNormal v)
normal {t} v p with normalize t
... | result w q = cong scan (unique w v (chain (flip q) p))

stable : ∀ {t u : Index} → t ≈ u → level t ≡ level u
stable {u = u} p with normalize u
... | result v q = normal v (chain p q)

inside : ∀ t → level (s t) ≡ step (level t)
inside t with normalize t
... | result v p = normal (N.succ v) (C.succC p)

-- In this context every weakened closed term converts to a numeral.
closed : ∀ {t} (u : Term empty nat) → t ≈ walk names there u → level t ≡ finite (C.answer u)
closed u p = stable (chain p (renameEq there (C.convertsToAnswer u))) ∙ at (C.answer u)
  where
  at : ∀ k → level (walk names there (numeral {empty} k)) ≡ finite k
  at zero = refl
  at (suc k) = inside (walk names there (numeral {empty} k)) ∙ cong step (at k)

value : Index → Nat → Nat
value t n = C.interpret t (C.put n C.emptyD)

-- Relate pointwise interpretation to the closed evaluator after substitution.
specialize : ∀ t n → value t n ≡ C.answer (instantiate t (numeral n))
specialize t n = cong (value t) (sym (C.numeralD n)) ∙
  (C.sound {ρ = C.emptyD} {θ = C.emptyD}
    (chain (C.beta t (numeral n)) (C.convertsToAnswer _)) (λ ()) ∙ C.numeralD _)

-- A resolved level must be least. A retained body must still convert to the input.
Correct : Index → Level → Set
Correct t (finite k) = L.Supremum (value t) (L.fin k)
Correct t omega = L.Supremum (value t) (L.omega+ 0)
Correct t (supNat u) = t ≈ u

private
  Shape : Index → Level → Set
  Shape t (finite k) = ∀ n → value t n ≡ k
  Shape t omega = ∀ n → n L.≤ value t n
  Shape t (supNat u) = t ≡ u

  up : ∀ t l → Shape t l → Shape (s t) (step l)
  up t (finite k) p n = cong suc (p n)
  up t omega p n = L.weaken (p n)
  up t (supNat u) p = cong s p

  shape : ∀ t → Shape t (scan t)
  shape z _ = refl
  shape (s t) = up t (scan t) (shape t)
  shape (var here) = L.≤-refl
  shape (app _ _) = refl
  shape (bind _ _) = refl
  shape (recN _ _ _) = refl

  same : ∀ {t u : Index} → t ≈ u → ∀ n → value t n ≡ value u n
  same eq n = C.sound {ρ = C.put n C.emptyD} {θ = C.put n C.emptyD} eq
                      λ { here → refl ; (there ()) }

  justify : ∀ {t u} l → t ≈ u → Shape u l → Correct t l
  justify (finite k) eq p = L.constantAt (λ n → same eq n ∙ p n)
  justify {t} omega eq p = L.cofinal (λ n → n) reaches
    where
    reaches : ∀ n → n L.≤ value t n
    reaches n rewrite same eq n = p n
  justify (supNat _) eq refl = eq

correct : ∀ t → Correct t (level t)
correct t with normalize t
... | result v p = justify (scan (readNormal v)) p (shape (readNormal v))

import UniverseBounds as U
open U.JointBounds using (gap)

-- The same symbolic verdict covers two different mathematical bounds.
slowZero : Index → Index
slowZero = recN z (lam (lam (var here)))

slow : Index
slow = s (slowZero parameter)

slowStays : level slow ≡ supNat slow
slowStays = refl

slowAtZero : level (s (slowZero z)) ≡ finite 1
slowAtZero = refl

slowLeast : L.Supremum (value slow) (L.fin 1)
slowLeast = L.constantAt allOne
  where
  allOne : ∀ n → value slow n ≡ 1
  allOne zero = refl
  allOne (suc n) = allOne n

-- Subtract m by applying predecessor m times to the bound n.
minus : Nat → N.Neutral Γ nat
minus zero = N.var here
minus (suc m) = N.elim N.zero (N.lambda (N.lambda (N.neutral (N.var (there here))))) (minus m)

body : Nat → Index
body m = s (readNormal (N.neutral (minus m)))

noCut : level (body 0) ≡ omega
noCut = refl

cutStays : ∀ m → level (body (suc m)) ≡ supNat (body (suc m))
cutStays m = normal (N.succ (N.neutral (minus (suc m)))) C.same

pred : Nat → Nat
pred = C.foldN 0 (λ k _ → k)

shift : ∀ m n → pred (gap m n) ≡ gap (suc m) n
shift zero zero = refl
shift (suc m) zero = refl
shift zero (suc n) = refl
shift (suc m) (suc n) = shift m n

compute : ∀ m n → value (readNormal (N.neutral (minus m))) n ≡ gap m n
compute zero n = refl
compute (suc m) n = cong pred (compute m n) ∙ shift m n

through : ∀ m n → n U.≤ m → value (body m) n ≡ 1
through m n p = cong suc (compute m n ∙ U.ProductClient.agrees-through m n p)

cutLeast : ∀ m → L.Supremum (value (body m)) (L.omega+ 0)
cutLeast m = L.cofinal (λ k → m + k) reaches
  where
  at : ∀ c k → gap c (c + k) ≡ k
  at zero k = refl
  at (suc c) k = at c k

  reaches : ∀ k → k L.≤ value (body m) (m + k)
  reaches k rewrite compute m (m + k) | at m k = L.weaken (L.≤-refl k)

stuck : level (s (app stuckFunction parameter)) ≡ supNat (s (app stuckFunction parameter))
stuck = refl

applied : level (s (app (recN identity (lam (lam (var here))) (s z)) parameter)) ≡ omega
applied = refl
