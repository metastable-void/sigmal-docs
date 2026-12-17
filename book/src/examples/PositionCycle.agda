{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module PositionCycle where

open import Agda.Builtin.Int using (Int; pos; negsuc)
open import OptionWire using (Fin; first; next)
open import WellFounded using
  (N; zero; suc; _≤_; z≤; s≤; _<_; predecessors; _≡_; refl; Remainder; remainder;
   Option; none; some; less?)
open WellFounded.DivisionEquation using (_+_)
open Remainder
open import SignedResidues using
  (mask; powerOfTwo; succLeft; last; weaken; boundedIndex; complement; lowBits)

-- The proof writer supplies the distance after the position and its
-- zero-based index. The checked function in fin-position.sigmal uses
-- those two naturals to recover the original bound and value.
module Replay where
  open import Agda.Builtin.Nat using (_-_)
  open import Agda.Builtin.Sigma using (Σ; _,_)
  open import IntegerConversions using (magnitude)
  open WellFounded.DivisionEquation using (cong)

  position : (b i : N) → Fin (suc (b + i))
  position b zero = first
  position b (suc i) = next (position b i)

  index : ∀ b i → magnitude (position b i) ≡ i
  index b zero = refl
  index b (suc i) = cong suc (index b i)

  grow : Σ N Fin → Σ N Fin
  grow (n , p) = suc n , next p

  rebuild : N → N → Σ N Fin
  rebuild b i = suc (b + i) , position b i

  roundTrip : ∀ {n} (p : Fin n) →
    rebuild (n - suc (magnitude p)) (magnitude p) ≡ (n , p)
  roundTrip first = refl
  roundTrip (next p) = cong grow (roundTrip p)

-- The reference implementation walks the finite positions directly.
twice : N → N
twice zero = zero
twice (suc i) = suc (suc (twice i))

twiceValue : ∀ n → twice n ≡ n + n
twiceValue zero = refl
twiceValue (suc i) rewrite twiceValue i | succLeft i i = refl

top : N → N
top zero = zero
top (suc w) = suc (twice (top w))

sameMask : ∀ w → top w ≡ mask w
sameMask zero = refl
sameMask (suc w) rewrite sameMask w | twiceValue (mask w) = refl

advance : ∀ {n} → Fin n → Option (Fin n)
advance {suc zero} first = none
advance {suc (suc _)} first = some (next first)
advance (next i) with advance i
... | none = none
... | some j = some (next j)

-- A successful comparison supplies exactly the bound of the next position.
checked : ∀ {r k} → Option (suc r < suc k) → Option (Fin (suc k))
checked none = none
checked (some (s≤ q)) = some (boundedIndex q)

oneStep : ∀ {r k} (p : r ≤ k) →
  advance (boundedIndex p) ≡ checked (less? (suc r) (suc k))
oneStep {k = zero} z≤ = refl
oneStep {k = suc _} z≤ = refl
oneStep (s≤ {m = r} {n = k} p) rewrite oneStep p with less? (suc r) (suc k)
... | none = refl
... | some (s≤ q) = refl

cycle : (k n : N) → Fin (suc k)
cycle k zero = first
cycle k (suc n) with advance (cycle k n)
... | none = first
... | some j = j

cycles : ∀ k n → cycle k n ≡ boundedIndex (predecessors (smaller (remainder n k)))
cycles k zero = refl
cycles k (suc n) rewrite cycles k n with remainder n k
... | prev rewrite oneStep (predecessors (smaller prev)) with less? (suc (value prev)) (suc k)
...   | none = refl
...   | some (s≤ q) = refl

reverse : ∀ {n} → Fin n → Fin n
reverse {suc k} first = last k
reverse (next i) = weaken (reverse i)

reversed : ∀ {r k} (p : r ≤ k) → reverse (boundedIndex p) ≡ complement p
reversed z≤ = refl
reversed (s≤ p) rewrite reversed p = refl

extract : (w : N) → Int → Fin (powerOfTwo w)
extract w (pos n) = cycle (mask w) n
extract w (negsuc n) = reverse (cycle (mask w) n)

agrees : ∀ w (p : 0 < w) x → extract w x ≡ lowBits w p x
agrees w p (pos n) = cycles (mask w) n
agrees w p (negsuc n) rewrite cycles (mask w) n =
  reversed (predecessors (smaller (remainder n (mask w))))
