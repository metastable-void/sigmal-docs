{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

-- The meaning of a universe level: levels as the ordinals below ω + ω,
-- and the three table rules for a supremum over a natural-number binder.
module LevelModel where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)

data ⊥ : Set where

data _≤_ : Nat → Nat → Set where
  z≤ : ∀ {n} → zero ≤ n
  s≤ : ∀ {m n} → m ≤ n → suc m ≤ suc n

≤-refl : ∀ n → n ≤ n
≤-refl zero = z≤
≤-refl (suc n) = s≤ (≤-refl n)

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤ _ = z≤
≤-trans (s≤ p) (s≤ q) = s≤ (≤-trans p q)

weaken : ∀ {m n} → m ≤ n → m ≤ suc n
weaken z≤ = z≤
weaken (s≤ p) = s≤ (weaken p)

data Lv : Set where
  fin : Nat → Lv
  omega+ : Nat → Lv

next : Lv → Lv
next (fin n) = fin (suc n)
next (omega+ k) = omega+ (suc k)

data _⊑_ : Lv → Lv → Set where
  fin-fin : ∀ {m n} → m ≤ n → fin m ⊑ fin n
  fin-omega : ∀ {m k} → fin m ⊑ omega+ k
  omega-omega : ∀ {j k} → j ≤ k → omega+ j ⊑ omega+ k

-- `b` bounds the pointwise finite levels of `f`, and lies below every other bound.
Bound : (Nat → Nat) → Lv → Set
Bound f b = ∀ n → fin (f n) ⊑ b

record Supremum (f : Nat → Nat) (b : Lv) : Set where
  constructor supremum
  field
    bounds : Bound f b
    least : ∀ c → Bound f c → b ⊑ c

-- Row 1. Every input gives the same level, and Nat has a witness.
constantAt : ∀ {f k} → (∀ n → f n ≡ k) → Supremum f (fin k)
constantAt {f} {k} eq = supremum upper least
  where
  upper : Bound f (fin k)
  upper n rewrite eq n = fin-fin (≤-refl k)

  least : ∀ b → Bound f b → fin k ⊑ b
  least b cover with cover zero
  ... | p rewrite eq zero = p

constant : ∀ k → Supremum (λ _ → k) (fin k)
constant k = constantAt (λ _ → refl)

-- Row 2. A witness reaching each finite level rules out every finite bound.
tooLarge : ∀ {m} → suc m ≤ m → ⊥
tooLarge (s≤ p) = tooLarge p

cofinal : ∀ {f} (w : Nat → Nat) → (∀ k → k ≤ f (w k)) → Supremum f (omega+ zero)
cofinal {f} w reaches = supremum (λ _ → fin-omega) least
  where
  least : ∀ b → Bound f b → omega+ zero ⊑ b
  least (omega+ k) _ = omega-omega z≤
  least (fin m) bound with bound (w (suc m))
  ... | fin-fin p with tooLarge (≤-trans (reaches (suc m)) p)
  ...   | ()

unbounded : ∀ c → Supremum (λ n → n + c) (omega+ zero)
unbounded c = cofinal (λ n → n) reaches
  where
  reaches : ∀ n → n ≤ (n + c)
  reaches zero = z≤
  reaches (suc n) = s≤ (reaches n)

-- A supremum is unique, so a checker that reports one cannot be contradicted by another.
≤-antisym : ∀ {m n} → m ≤ n → n ≤ m → m ≡ n
≤-antisym z≤ z≤ = refl
≤-antisym (s≤ p) (s≤ q) with ≤-antisym p q
... | refl = refl

⊑-antisym : ∀ {a b} → a ⊑ b → b ⊑ a → a ≡ b
⊑-antisym (fin-fin p) (fin-fin q) with ≤-antisym p q
... | refl = refl
⊑-antisym (omega-omega p) (omega-omega q) with ≤-antisym p q
... | refl = refl

unique : ∀ {f a b} → Supremum f a → Supremum f b → a ≡ b
unique p q = ⊑-antisym (Supremum.least p _ (Supremum.bounds q)) (Supremum.least q _ (Supremum.bounds p))

-- Successor does not move inside a supremum: sup (n. S n) is ω, and S (sup (n. n)) is ω + 1.
inside : Supremum (λ n → n + 1) (omega+ zero)
inside = unbounded 1

outside : next (omega+ zero) ≡ omega+ 1
outside = refl

differ : omega+ 1 ⊑ omega+ zero → ⊥
differ (omega-omega ())

-- The fixed maximum of a finite level and its successor.
max : Nat → Nat → Nat
max zero n = n
max (suc m) zero = suc m
max (suc m) (suc n) = suc (max m n)

max-successor : ∀ k → max k (suc k) ≡ suc k
max-successor zero = refl
max-successor (suc k) with max k (suc k) | max-successor k
... | _ | refl = refl

-- A row bound can itself be infinite. Grouping finite entries by row
-- preserves all upper bounds whenever the row suprema exist.
⊑-trans : ∀ {a b c} → a ⊑ b → b ⊑ c → a ⊑ c
⊑-trans (fin-fin p) (fin-fin q) = fin-fin (≤-trans p q)
⊑-trans (fin-fin _) fin-omega = fin-omega
⊑-trans fin-omega (omega-omega _) = fin-omega
⊑-trans (omega-omega p) (omega-omega q) = omega-omega (≤-trans p q)

module Rows (f : Nat → Nat → Nat) (row : Nat → Lv)
            (tight : ∀ i → Supremum (f i) (row i)) where
  collect : ∀ {b} → (∀ i → Bound (f i) b) → ∀ i → row i ⊑ b
  collect cover i = Supremum.least (tight i) _ (cover i)

  expand : ∀ {b} → (∀ i → row i ⊑ b) → ∀ i → Bound (f i) b
  expand cover i j = ⊑-trans (Supremum.bounds (tight i) j) (cover i)

module TwoInputs where
  level : Nat → Nat → Nat
  level zero j = 1
  level (suc _) j = j + 1

  row : Nat → Lv
  row zero = fin 1
  row (suc _) = omega+ 0

  rows : ∀ i → Supremum (level i) (row i)
  rows zero = constant 1
  rows (suc _) = inside

  -- For fixed j the second row attains the bound, even when j is zero.
  columns : ∀ j → Supremum (λ i → level i j) (fin (j + 1))
  columns j = supremum covers (λ b p → p 1)
    where
    first : ∀ n → 1 ≤ (n + 1)
    first zero = s≤ z≤
    first (suc n) = s≤ z≤

    covers : Bound (λ i → level i j) (fin (j + 1))
    covers zero = fin-fin (first j)
    covers (suc i) = fin-fin (≤-refl _)

  upper : ∀ i → Bound (level i) (omega+ 0)
  upper _ _ = fin-omega

  least : ∀ {b} → (∀ i → Bound (level i) b) → omega+ 0 ⊑ b
  least p = Rows.collect level row rows p 1
