{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

-- Stored, Items, Tele and Rows use levels determined by uniform parameters. Tower and AnyType use
-- Agda rules beyond the first Sigmal profile.
module IndexedLevelProposal where

open import Agda.Primitive using (Level; lzero; lsuc; Setω)
open import Agda.Builtin.Bool using (Bool)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
import LevelModel as L

level : Nat → Level
level zero = lzero
level (suc n) = lsuc (level n)

-- As a uniform parameter the number may fix the universe, and the stored type fits one level up.
data Stored (n : Nat) : Set (level (suc n)) where
  keep : Set (level n) → Stored n

-- A family whose constructors differ by the number is a match that computes a type.
data Base : Set where
  base : Nat → Base

Tower : (n : Nat) → Set (level n)
Tower zero = Base
Tower (suc n) = Stored n

unstep : ∀ n → Tower (suc n) → Set (level n)
unstep n (keep A) = A

-- A constructor that stores a type of every finite level puts its family above all of them.
data AnyType : Setω where
  pack : ∀ n → Set (level n) → AnyType

levelOf : AnyType → Nat
levelOf (pack n _) = n

-- A type at a caller-supplied level, and a package that carries the level.
record At (n : Nat) : Set (level (suc n)) where
  constructor at
  field A : Set (level n)

record Packed : Setω where
  constructor packed
  field
    n : Nat
    A : Set (level n)

forget : (n : Nat) → At n → Packed
forget n x = packed n (At.A x)

openAt : (p : Packed) → At (Packed.n p)
openAt p = at (Packed.A p)

same-level : ∀ n x → Packed.n (forget n x) ≡ n
same-level n x = refl

same-carrier : ∀ n x → At.A (openAt (forget n x)) ≡ At.A x
same-carrier n x = refl

-- A large parameter fixes one small carrier for the entire list.
data Items (p : Packed) : Set (level (Packed.n p)) where
  empty : Items p
  push : Packed.A p → Items p → Items p

headOr : (p : Packed) → Packed.A p → Items p → Packed.A p
headOr p fallback empty = fallback
headOr p fallback (push x _) = x

first-item : ∀ p x fallback xs → headOr p fallback (push x xs) ≡ x
first-item p x fallback xs = refl

none : ∀ p fallback → headOr p fallback empty ≡ fallback
none p fallback = refl

numbers = packed 0 Nat
types = packed 1 Set

seven : headOr numbers 0 (push 7 empty) ≡ 7
seven = refl

recovered : headOr types Bool (push Nat empty) ≡ Nat
recovered = refl

answer : headOr types Bool (push Nat empty)
answer = headOr numbers 0 (push 7 empty)

-- Adding a Packed field would require ω to fit at a finite level.
no-stored-package : ∀ k → L.omega+ 0 L.⊑ L.fin k → L.⊥
no-stored-package k ()

-- Each result universe in the proposed Tower match lives one level higher.
-- Even a finite upper bound on all these successors is impossible.
no-fixed-motive-level : ∀ u → L.Bound (λ n → n + 1) (L.fin u) → L.⊥
no-fixed-motive-level u bounded with L.Supremum.least (L.unbounded 1) (L.fin u) bounded
... | ()

-- The result sort may use u. The length changes between a node and its tail.
data Tele (u : Nat) : Nat → Set (level (suc u)) where
  end : Tele u 0
  more : ∀ k → Set (level u) → Tele u k → Tele u (suc k)

firstOr : ∀ u k → Set (level u) → Tele u k → Set (level u)
firstOr u .0 fallback end = fallback
firstOr u .(suc k) fallback (more k A rest) = A

-- The caller can still be generic over the computation that supplies u.
first-stored : ∀ (f : Nat → Nat) n k (A fallback : Set (level (f n))) (xs : Tele (f n) k) →
  firstOr (f n) (suc k) fallback (more k A xs) ≡ A
first-stored f n k A fallback xs = refl

small : Tele 0 1
small = more 0 Nat end

large : Tele 1 1
large = more 0 Set end

-- A field whose type lives at level one fits at u = 1 but fails at u = 0.
fits-at-one : L.fin 1 L.⊑ L.fin 1
fits-at-one = L.fin-fin (L.≤-refl 1)

fails-generically : ((u : Nat) → L.fin 1 L.⊑ L.fin u) → L.⊥
fails-generically fits with fits 0
... | L.fin-fin ()

-- A continuation accepting a type at S u has a domain at S (S u).
successor-too-high : ∀ {u} → suc u L.≤ u → L.⊥
successor-too-high (L.s≤ p) = successor-too-high p

domain-too-high : ∀ u → L.fin (suc (suc u)) L.⊑ L.fin (suc u) → L.⊥
domain-too-high u (L.fin-fin p) = successor-too-high p

-- A row returns a value of type P k. These types share the same level.
data Rows (u : Nat) (P : Nat → Set (level u)) : Set (level u) where
  End : Rows u P
  More : ((k : Nat) → P k) → Rows u P → Rows u P

firstAt : ∀ u P k → P k → Rows u P → P k
firstAt u P k fallback End = fallback
firstAt u P k fallback (More row rest) = row k

first-row : ∀ u P k fallback row rest →
  firstAt u P k fallback (More row rest) ≡ row k
first-row u P k fallback row rest = refl

empty-row : ∀ u P k fallback → firstAt u P k fallback End ≡ fallback
empty-row u P k fallback = refl
