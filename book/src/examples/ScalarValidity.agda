{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ScalarValidity where

open import Agda.Builtin.Nat using (_<_; _-_; _+_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Maybe using (nothing; just)
open import FunctionTerms
open import FunctionConversion using (U; Empty)
open import FunctionNormalization using (absurd)
open import FunctionTyping using (param; nil; Assigns; hereP; skipP; _⊢_∶_; lambda; weakenP; renameTyped)
open import KeyPayloadTyping using (call)
open import NumericKeys using (numeral)
open import ScalarInstall using (Γ; N; _⇒_; useCut; natural; number)
open import ScalarTree using (choose)
open import ScalarPreservation using (module At; _↝_; _then_; beta; along)
open import ResolvedKeyConversion using (up; module Read)
open import ClosedSymbols using (local)
open import OptionWire using (first)
open import OctetKeys using (obtain)
open import FiniteSums using (shift; offset)
open import SequenceLiterals using (validScalar; Scalar; readScalar; scalar; Holds; recognizeScalar) renaming (yes to witness; number to code)
import InterfaceSubstitution as I

-- The first of the four resolved sites names Bool in this context.
brand = up 10 (Read.term 4 (local first))
flag = App (var 8) brand
yes = App (var 6) brand
no = App (var 7) brand

signature = param (param (param nil (U 0)) (var 0)) (var 1)
slots = no ∷ yes ∷ flag ∷ []
installation = I.assignment 6 signature Γ slots

checked : I.verdict installation ≡ I.passes
checked = refl

declared : Assigns signature Γ (I.images slots)
declared = obtain installation checked

formed : Γ ⊢ flag ∶ U 0
formed = Assigns.typed declared (skipP (skipP hereP))

on : Γ ⊢ yes ∶ flag
on = Assigns.typed declared (skipP hereP)

off : Γ ⊢ no ∶ flag
off = Assigns.typed declared hereP

rejectRest = Lam N (up 1 flag) (up 1 no)

ends : Γ ⊢ rejectRest ∶ N ⇒ flag
ends = lambda natural (renameTyped weakenP formed) (renameTyped weakenP off)

check : ∀ {x g} → Γ ⊢ x ∶ flag → Γ ⊢ g ∶ N ⇒ flag →
        ∀ k → Γ ⊢ choose flag x g k ∶ N ⇒ flag
check p q k = call (N ⇒ flag) (useCut formed p q) (number k)

value : Bool → Term
value true = yes
value false = no

ifTrue : Bool → Bool → Bool → Bool
ifTrue true x y = x
ifTrue false x y = y

-- Once the first a inputs are exhausted, the next b end at a + b.
move : ∀ a b n → (n < a) ≡ false → (n - a < b) ≡ (n < a + b)
move a b n p = sym (shift a b (n - a)) ∙ cong (_< a + b) (offset a n p)

module Ranges (a b c : Nat) where
  upper = choose flag yes rejectRest c
  gap = choose flag no upper b
  test = choose flag yes gap a

  upperOK = check on ends c
  gapOK = check off upperOK b

  typed : Γ ⊢ test ∶ N ⇒ flag
  typed = check on gapOK a

  high : ∀ n → App upper (numeral n) ↝ value (n < c)
  high n with n < c in p
  ... | true = At.below formed on ends c n p
  ... | false = At.above formed on ends c n p then beta

  middle : ∀ n → App gap (numeral n) ↝ value (ifTrue (n < b) false (n < b + c))
  middle n with n < b in p
  ... | true = At.below formed off upperOK b n p
  ... | false = At.above formed off upperOK b n p then
                along (high (n - b)) (cong value (move b c n p))

  allowed : Nat → Bool
  allowed n = ifTrue (n < a) true (ifTrue (n < a + b) false (n < a + (b + c)))

  computes : ∀ n → App test (numeral n) ↝ value (allowed n)
  computes n with n < a in p
  ... | true = At.below formed on gapOK a n p
  ... | false = At.above formed on gapOK a n p then
    along (middle (n - a))
      (cong₂ (λ u v → value (ifTrue u false v)) (move a b n p) (move a (b + c) n p))

module Unicode = Ranges 0xD800 0x800 0x102000

ranges : ∀ n → Unicode.allowed n ≡ validScalar n
ranges n with n < 0xD800 | n < 0xE000
... | true | _ = refl
... | false | true = refl
... | false | false = refl

correct : ∀ n → App Unicode.test (numeral n) ↝ value (validScalar n)
correct n = along (Unicode.computes n) (cong value (ranges n))

accepts : ∀ s → App Unicode.test (numeral (code s)) ↝ yes
accepts (scalar n p) = along (correct n) (truth p)
  where
    truth : ∀ {b} → Holds b → value b ≡ yes
    truth witness = refl

rejects : ∀ n → readScalar n ≡ nothing → App Unicode.test (numeral n) ↝ no
rejects n p = along (correct n) (failure {validScalar n} (λ h → impossible (sym (recognizeScalar (scalar n h)) ∙ p)))
  where
    impossible : ∀ {s : Scalar} → just s ≡ nothing → Empty
    impossible ()

    failure : ∀ {b} → (Holds b → Empty) → value b ≡ no
    failure {true} refute = absurd (refute witness)
    failure {false} _ = refl
