{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module SymbolBootstrap where

open import FunctionTerms using (Nat; zero; suc; List; _≡_; refl; cong; sym; _∙_)
open import ClosedSymbols using (Key; text; natural; bytes; local; replay)
open import RecordFieldComparison using (Result; done)
open import SequenceLiterals using (Scalar)
open import OptionWire using (Byte)

-- Nat in Key is a raw count. The branded family below comes later.
module Public (Site : Set) (n t b : Site) where
  Sym = Key Site

  data Count (brand : Sym) : Set where
    start : Count brand
    next : Count brand → Count brand

  data Box (brand : Sym) (A : Set) : Set where
    wrap : A → Box brand A

  Number = Count (local n)
  Text = Box (local t) (List Scalar)
  ByteString = Box (local b) (List Byte)

  lower : Number → Nat
  lower start = zero
  lower (next k) = suc (lower k)

  raise : Nat → Number
  raise zero = start
  raise (suc k) = next (raise k)

  restore : ∀ k → raise (lower k) ≡ k
  restore start = refl
  restore (next k) = cong next (restore k)

  count : ∀ k → lower (raise k) ≡ k
  count zero = refl
  count (suc k) = cong suc (count k)

  -- A description of the input to each operation, after site resolution.
  data Input : Set where
    fromText : Text → Input
    fromNat : Number → Input
    fromBytes : ByteString → Input
    fromSite : Site → Input

  key : Input → Sym
  key (fromText (wrap xs)) = text xs
  key (fromNat k) = natural (lower k)
  key (fromBytes (wrap xs)) = bytes xs
  key (fromSite s) = local s

  recover : Sym → Input
  recover (text xs) = fromText (wrap xs)
  recover (natural k) = fromNat (raise k)
  recover (bytes xs) = fromBytes (wrap xs)
  recover (local s) = fromSite s

  exact : ∀ i → recover (key i) ≡ i
  exact (fromText (wrap xs)) = refl
  exact (fromNat k) = cong fromNat (restore k)
  exact (fromBytes (wrap xs)) = refl
  exact (fromSite s) = refl

  complete : ∀ s → key (recover s) ≡ s
  complete (text xs) = refl
  complete (natural k) = cong natural (count k)
  complete (bytes xs) = refl
  complete (local s) = refl

  injective : ∀ {i j} → key i ≡ key j → i ≡ j
  injective {i} {j} e = sym (exact i) ∙ (cong recover e ∙ exact j)

module Paths where
  open import LocalSiteReplay using (Anchor; first; second; shared; Slot; encode; decode;
                                      swapped; exchange; roundtrip; undo; exports; Void; module Owner)
  open Owner Nat Nat Anchor
  module Producer = Declaration 3 7
  shape = Producer.template (λ k → k) exports

  -- The second path reorders the slots, keeping the producer's template.
  origin : Nat → Anchor → Origin
  origin u k = at u 7 shape k

  via : Nat → (Slot → Anchor) → Slot → Result Void Origin
  via u resolve r = done (origin u (resolve r))

  open Public Origin (origin 3 first) (origin 3 second) (origin 3 shared)

  left right : Anchor → Result Void Sym
  left k = replay (via 3 decode) (local (encode k))
  right k = replay (via 3 swapped) (local (encode (exchange k)))

  leftKey : ∀ k → left k ≡ done (key (fromSite (origin 3 k)))
  leftKey k rewrite roundtrip k = refl

  rightKey : ∀ k → right k ≡ done (key (fromSite (origin 3 k)))
  rightKey k rewrite roundtrip (exchange k) | undo k = refl

  diamond : ∀ k → left k ≡ right k
  diamond k = leftKey k ∙ sym (rightKey k)

  -- Switching only the decoder is bijective but points to a different binder.
  wrongBrand : replay (via 3 swapped) (local (encode first)) ≡ left first → Void
  wrongBrand ()

  copiedUnit : ∀ k → replay (via 4 decode) (local (encode k)) ≡ left k → Void
  copiedUnit k ()

  two : key (fromNat (next (next start))) ≡ natural 2
  two = refl
