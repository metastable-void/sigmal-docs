{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module TargetWord where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)
open import DependentReductions using (Vec; nil; cons)
open import FunctionTerms using (cong; _∙_)
open import IntegerConversions using (Empty; absurd; impossible; justValue)

-- The first element is the low bit. No target byte order is assumed.
Word : Nat → Set
Word = Vec Bool

fill : ∀ w → Bool → Word w
fill zero b = nil
fill (suc w) b = cons w b (fill w b)

double : Nat → Nat
double n = n + n

value : ∀ {w} → Word w → Nat
value nil = 0
value (cons w false hi) = double (value hi)
value (cons w true hi) = suc (double (value hi))

-- This profile's logical packed form carries all w bits.
bits : ∀ {w} → Word w → List Bool
bits nil = []
bits (cons w b hi) = b ∷ bits hi

prepend : ∀ w → Bool → Maybe (Word w) → Maybe (Word (suc w))
prepend w b nothing = nothing
prepend w b (just hi) = just (cons w b hi)

replay : (w : Nat) → List Bool → Maybe (Word w)
replay zero [] = just nil
replay zero (_ ∷ _) = nothing
replay (suc w) [] = nothing
replay (suc w) (b ∷ bs) = prepend w b (replay w bs)

round-trip : ∀ {w} (x : Word w) → replay w (bits x) ≡ just x
round-trip nil = refl
round-trip (cons w b hi) rewrite round-trip hi = refl

exact-bits : ∀ w bs {x} → replay w bs ≡ just x → bits x ≡ bs
exact-bits zero [] refl = refl
exact-bits zero (_ ∷ _) ()
exact-bits (suc w) [] ()
exact-bits (suc w) (b ∷ bs) p with replay w bs in rest
... | nothing = absurd (impossible p)
... | just hi with justValue p
...   | refl = cong (b ∷_) (exact-bits w bs rest)

-- Carry past the last bit is the only failure of checked increment.
increment : ∀ {w} → Word w → Maybe (Word w)
increment nil = nothing
increment (cons w false hi) = just (cons w true hi)
increment (cons w true hi) with increment hi
... | nothing = nothing
... | just next = just (cons w false next)

add-suc : ∀ a b → a + suc b ≡ suc (a + b)
add-suc zero b = refl
add-suc (suc a) b = cong suc (add-suc a b)

double-suc : ∀ n → double (suc n) ≡ suc (suc (double n))
double-suc n = cong suc (add-suc n n)

exact : ∀ {w} (x y : Word w) → increment x ≡ just y → value y ≡ suc (value x)
exact nil y ()
exact (cons w false hi) .(cons w true hi) refl = refl
exact (cons w true hi) y p with increment hi in carry
... | nothing = absurd (impossible p)
... | just next with justValue p
...   | refl = cong double (exact hi next carry) ∙ double-suc (value hi)

all-ones : ∀ w → increment (fill w true) ≡ nothing
all-ones zero = refl
all-ones (suc w) rewrite all-ones w = refl

only-all-ones : ∀ {w} (x : Word w) → increment x ≡ nothing → x ≡ fill w true
only-all-ones nil _ = refl
only-all-ones (cons w false hi) ()
only-all-ones (cons w true hi) p with increment hi in carry
... | nothing = cong (cons w true) (only-all-ones hi carry)
... | just next with p
...   | ()

wrap : ∀ {w} → Word w → Word w
wrap {w} x with increment x
... | just y = y
... | nothing = fill w false

wrap-max : ∀ w → wrap (fill w true) ≡ fill w false
wrap-max w rewrite all-ones w = refl

extend : ∀ {w} → (extra : Nat) → Word w → Word (w + extra)
extend extra nil = fill extra false
extend extra (cons w b hi) = cons (w + extra) b (extend extra hi)

zeros-value : ∀ w → value (fill w false) ≡ 0
zeros-value zero = refl
zeros-value (suc w) rewrite zeros-value w = refl

same-number : ∀ {w} extra (x : Word w) → value (extend extra x) ≡ value x
same-number extra nil = zeros-value extra
same-number extra (cons w false hi) = cong double (same-number extra hi)
same-number extra (cons w true hi) = cong suc (cong double (same-number extra hi))

-- One shared source magnitude, with 32 or 64 selected by the target input.
x32 : Word 32
x32 = fill 32 true

x64 : Word 64
x64 = extend 32 x32

small-input : value x32 ≡ 0xFFFFFFFF
small-input = refl

large-input : value x64 ≡ 0xFFFFFFFF
large-input = same-number 32 x32 ∙ small-input

proof-at-32 : wrap x32 ≡ fill 32 false
proof-at-32 = wrap-max 32

result-at-64 : value (wrap x64) ≡ 0x100000000
result-at-64 = refl

no-proof-at-64 : wrap x64 ≡ fill 64 false → Empty
no-proof-at-64 ()

-- Treating the 32-bit payload as a complete 64-bit one fails validation.
changed-carrier-width : replay 64 (bits x32) ≡ nothing
changed-carrier-width = refl
