{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ScalarRanges where

open import Agda.Builtin.Nat using (Nat; _+_; _<_)
open import Agda.Builtin.Bool using (true; false)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import FunctionTerms using (_≡_; refl; cong; sym; _∙_)
open import FunctionConversion using (Empty)
open import FunctionNormalization using (absurd)
open import IntegerConversions using (justValue)
open import JointLevelComparison using (Either; left; right)
open import SequenceLiterals using (Holds; yes; Scalar; scalar; validScalar; number; readScalar; recognizeScalar)
open import FiniteSums
open Block

-- The first branch starts at zero. The second skips all 2048 surrogates.
module Ranges (A : Block 0xD800) (B : Block 0x102000) where
  Point = Either (Tree A) (Tree B)

  code : Point → Nat
  code (left i) = rank A i
  code (right i) = 0xE000 + rank B i

  valid : ∀ p → Holds (validScalar (code p))
  valid (left i) rewrite small A i with rank A i < 0xE000
  ... | true = yes
  ... | false = yes
  valid (right i) = witness (small B i)
    where
      witness : ∀ {b} → b ≡ true → Holds b
      witness refl = yes

  classify : ∀ n → Holds (validScalar n) → Σ Point λ p → code p ≡ n
  classify n with n < 0xD800 in lo | n < 0xE000 in hi
  ... | true | _ = λ _ → let i = build A n lo in left (fst i) , snd i
  ... | false | true = λ ()
  ... | false | false with n < 0x110000 in end
  ...   | false = λ ()
  ...   | true = λ _ → let j = above 0xE000 B n hi end in right (fst j) , snd j

  separated : ∀ i j → code (left i) ≡ code (right j) → Empty
  separated i j e with sym (small A i) ∙ cong (_< 0xD800) e
  ... | ()

  injective : ∀ p q → code p ≡ code q → p ≡ q
  injective (left i) (left j) eq = cong left (unique A i j eq)
  injective (right i) (right j) eq = cong right (unique B i j (cancel 0xE000 {rank B i} {rank B j} eq))
  injective (left i) (right j) eq = absurd (separated i j eq)
  injective (right i) (left j) eq = absurd (separated j i (sym eq))

  encode : Scalar → Point
  encode (scalar n proof) = fst (classify n proof)

  decode : Point → Scalar
  decode p = scalar (code p) (valid p)

  exact : ∀ s → number (decode (encode s)) ≡ number s
  exact (scalar n proof) = snd (classify n proof)

  restore : ∀ s → decode (encode s) ≡ s
  restore s = justValue (sym (recognizeScalar _) ∙ (cong readScalar (exact s) ∙ recognizeScalar s))

  recover : ∀ p → encode (decode p) ≡ p
  recover p = injective _ p (exact (decode p))

module Points = Ranges (model lower) (model upper)
