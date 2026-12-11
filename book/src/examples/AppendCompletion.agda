{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module AppendCompletion where

open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Maybe using (Maybe; nothing; just)
open import FunctionTerms using (Nat; zero; suc; List; []; _∷_; _≡_; refl)
open import DependentReductions using (Vec; nil; cons)
open import OptionWire using (Byte; first; next)
open import WellFounded using (_≤_; z≤; s≤)
open import FunctionChecking using (yes; no)
open import FunctionNormalization using (natEq)

-- One entry per offered slot. A just records a byte supplied by this request.
-- These facts belong to the model; the adapter cannot inspect vacant memory.
Slots = Vec (Maybe Byte)

data Prefix : ∀ {m} → Nat → Slots m → List Byte → Set where
  empty : ∀ {m} {xs : Slots m} → Prefix 0 xs []
  byte : ∀ {m k b xs bs} → Prefix k xs bs → Prefix (suc k) (cons m (just b) xs) (b ∷ bs)

fits : ∀ {m k} {xs : Slots m} {bs} → Prefix k xs bs → k ≤ m
fits empty = z≤
fits (byte p) = s≤ (fits p)

inspect : ∀ {m} k (xs : Slots m) → Maybe (Σ (List Byte) (Prefix k xs))
inspect zero _ = just ([] , empty)
inspect (suc k) nil = nothing
inspect (suc k) (cons _ nothing _) = nothing
inspect (suc k) (cons _ (just b) xs) with inspect k xs
... | nothing = nothing
... | just (bs , p) = just (b ∷ bs , byte p)

complete-prefix : ∀ {m k} {xs : Slots m} {bs} (p : Prefix k xs bs) →
                  inspect k xs ≡ just (bs , p)
complete-prefix empty = refl
complete-prefix (byte p) rewrite complete-prefix p = refl

append : List Byte → List Byte → List Byte
append [] ys = ys
append (b ∷ bs) ys = b ∷ append bs ys

data Phase : Set where reading cancelling : Phase
data Status : Set where committed discarded badReport : Status

data State (m : Nat) : Set where
  held : Nat → Phase → List Byte → State m
  returned : Status → List Byte → State m

data Notice (m : Nat) : Set where
  requestCancel : Nat → Notice m
  -- The writer has stopped and the supplied slot facts are visible.
  stopped : Nat → Slots m → Maybe Nat → Notice m

step : ∀ {m} → State m → Notice m → State m
step owner@(returned _ _) _ = owner
step owner@(held id phase old) (requestCancel ticket) with natEq id ticket
... | no _ = owner
... | yes _ = held id cancelling old
step owner@(held id phase old) (stopped ticket slots count) with natEq id ticket
... | no _ = owner
... | yes _ with count
...   | nothing = returned discarded old
...   | just k with inspect k slots
...     | nothing = returned badReport old
...     | just (bs , _) = returned committed (append old bs)

once : ∀ {m} status bs (later : Notice m) → step (returned status bs) later ≡ returned status bs
once _ _ _ = refl

oneByte twoBytes hole : Slots 2
oneByte = cons 1 (just first) (cons 0 nothing nil)
twoBytes = cons 1 (just first) (cons 0 (just first) nil)
hole = cons 1 nothing (cons 0 (just first) nil)

oldBytes : List Byte
oldBytes = next first ∷ []
start = held {2} 7 reading oldBytes
awaitingStop = step start (requestCancel 7)

still-held : awaitingStop ≡ held 7 cancelling oldBytes
still-held = refl
late-success : step awaitingStop (stopped 7 oneByte (just 1)) ≡ returned committed (next first ∷ first ∷ [])
late-success = refl
unknown-progress : step awaitingStop (stopped 7 oneByte nothing) ≡ returned discarded oldBytes
unknown-progress = refl
full-offer : step start (stopped 7 twoBytes (just 2))
           ≡ returned committed (next first ∷ first ∷ first ∷ [])
full-offer = refl
oversized : step start (stopped 7 twoBytes (just 3)) ≡ returned badReport oldBytes
oversized = refl
wrong-slot : step start (stopped 7 hole (just 1)) ≡ returned badReport oldBytes
wrong-slot = refl
stale : step (held 8 reading oldBytes) (stopped 7 oneByte (just 1)) ≡ held 8 reading oldBytes
stale = refl
