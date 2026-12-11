{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordRebuild where

open import Agda.Primitive using (Level; lsuc)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import RecordExchange using (Fields; end; cons; Row; empty; put; Slot; here; later; observe)
open import DependentReductions using (Vec)

-- A client can project each field even if it cannot unfold the receiver.
-- The suffix starts at the type selected by the projected head.
module Client {ℓ : Level}
  (Receiver : ∀ {ks} → Fields ℓ ks → Set (lsuc ℓ))
  (head : ∀ {ks} k (A : Set ℓ) (rest : A → Fields ℓ ks) →
          Receiver (cons k A rest) → A)
  (tail : ∀ {ks} k (A : Set ℓ) (rest : A → Fields ℓ ks)
          (r : Receiver (cons k A rest)) → Receiver (rest (head k A rest r)))
  where

  copy : ∀ {ks} (R : Fields ℓ ks) → Receiver R → Row R
  copy end r = empty
  copy (cons k A rest) r = put a (copy (rest a) (tail k A rest r))
    where a = head k A rest r

  read : ∀ {k ks} (R : Fields ℓ ks) → Slot k ks → Receiver R → Σ (Set ℓ) (λ A → A)
  read (cons k A rest) here r = A , head k A rest r
  read (cons k A rest) (later s) r = read (rest (head k A rest r)) s (tail k A rest r)

  preserves : ∀ {k ks} (R : Fields ℓ ks) (s : Slot k ks) (r : Receiver R) →
              observe s (copy R r) ≡ read R s r
  preserves (cons k A rest) here r = refl
  preserves (cons k A rest) (later s) r =
    preserves (rest (head k A rest r)) s (tail k A rest r)

record Packet : Set where
  constructor make
  field
    n : Nat
    items : Vec Nat n

open Packet

rebuild : Packet → Packet
rebuild r = make (n r) (items r)

items-agree : (r : Packet) → items (rebuild r) ≡ items r
items-agree r = refl

by-length : (F : Nat → Set) (r : Packet) → F (n r) → F (n (rebuild r))
by-length F r v = v

at-literal : (n : Nat) (xs : Vec Nat n) → make n xs ≡ rebuild (make n xs)
at-literal n xs = refl

transport : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
transport P refl v = v

carry : (P : Packet → Set) (r : Packet) → r ≡ rebuild r → P r → P (rebuild r)
carry P r e v = transport P e v

record Blank : Set where
  constructor blank

rebuild-blank : Blank → Blank
rebuild-blank r = blank

at-empty-literal : blank ≡ rebuild-blank blank
at-empty-literal = refl
