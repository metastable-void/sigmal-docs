{-# OPTIONS --safe --without-K --no-cumulativity #-}

module IntegerConversions where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Int using (Int; pos; negsuc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; nothing; just)
open import OptionWire using (Fin; first; next)

magnitude : ∀ {n} → Fin n → Nat
magnitude first = zero
magnitude (next k) = suc (magnitude k)

within : (bound n : Nat) → Maybe (Fin bound)
within zero n = nothing
within (suc bound) zero = just first
within (suc bound) (suc n) with within bound n
... | nothing = nothing
... | just k = just (next k)

recognize : ∀ {n} (k : Fin n) → within n (magnitude k) ≡ just k
recognize first = refl
recognize (next k) rewrite recognize k = refl

data I8 : Set where
  nonnegative negative : Fin 128 → I8

widen : I8 → Int
widen (nonnegative k) = pos (magnitude k)
widen (negative k) = negsuc (magnitude k)

narrow : Int → Maybe I8
narrow (pos n) with within 128 n
... | nothing = nothing
... | just k = just (nonnegative k)
narrow (negsuc n) with within 128 n
... | nothing = nothing
... | just k = just (negative k)

roundTrip : (b : I8) → narrow (widen b) ≡ just b
roundTrip (nonnegative k) rewrite recognize k = refl
roundTrip (negative k) rewrite recognize k = refl

pastBound : ∀ bound extra → within bound (bound + extra) ≡ nothing
pastBound zero extra = refl
pastBound (suc bound) extra rewrite pastBound bound extra = refl

tooLow : ∀ extra → narrow (negsuc (128 + extra)) ≡ nothing
tooLow extra rewrite pastBound 128 extra = refl

tooHigh : ∀ extra → narrow (pos (128 + extra)) ≡ nothing
tooHigh extra rewrite pastBound 128 extra = refl

data Empty : Set where

absurd : ∀ {A : Set} → Empty → A
absurd ()

impossible : ∀ {A : Set} {a : A} → nothing ≡ just a → Empty
impossible ()

justValue : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
justValue refl = refl

cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl

withinValue : ∀ bound n {k} → within bound n ≡ just k → magnitude k ≡ n
withinValue zero n ()
withinValue (suc bound) zero refl = refl
withinValue (suc bound) (suc n) p with within bound n in rec
... | nothing = absurd (impossible p)
... | just j with justValue p
...   | refl = cong suc (withinValue bound n rec)

exact : ∀ z {b} → narrow z ≡ just b → widen b ≡ z
exact (pos n) p with within 128 n in rec
... | nothing = absurd (impossible p)
... | just k with justValue p
...   | refl = cong pos (withinValue 128 n rec)
exact (negsuc n) p with within 128 n in rec
... | nothing = absurd (impossible p)
... | just k with justValue p
...   | refl = cong negsuc (withinValue 128 n rec)

record Report : Set where
  constructor report
  field original : Int
        sum : Maybe I8

combine : (I8 → I8 → I8) → I8 → Int → Report
combine add left right with narrow right
... | nothing = report (widen left) nothing
... | just b = report (widen left) (just (add left b))

outside : ∀ add left right → narrow right ≡ nothing →
          combine add left right ≡ report (widen left) nothing
outside add left right failure rewrite failure = refl

inside : ∀ add left b → combine add left (widen b) ≡ report (widen left) (just (add left b))
inside add left b rewrite roundTrip b = refl
