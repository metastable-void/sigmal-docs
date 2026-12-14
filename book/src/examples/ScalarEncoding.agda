{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ScalarEncoding where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _-_; _<_)
open import Agda.Builtin.Bool using (true; false)
open import Agda.Builtin.Unit using (tt)
open import FunctionTerms using (List; []; _∷_; _≡_; refl; cong; cong₂; sym; _∙_)
open import JointLevelComparison using (Either; left; right)
open import FiniteSums
open Block using (Tree; rank; small)
open import SequenceLiterals using (Scalar; number; scalar; yes)
open import KeyPayloads using (ones; zeros)
open import ScalarRanges using (module Points)
open import FamilyConstructors using (mapList)
open import KeyPayloadTyping using (module Literals)

-- ScalarTree checks the arithmetic on numbers. The encode function takes a validated scalar.
module Arithmetic where
  split : ∀ {A B : Set} → Nat → (Nat → A) → (Nat → B) → Nat → Either A B
  split k f g n with n < k
  ... | true = left (f n)
  ... | false = right (g (n - k))

  pack : ∀ a → Nat → Tree (model a)
  pack single _ = tt
  pack (double a) = let f = pack a in split (size a) f f
  pack (plus a b) = split (size a) (pack a) (pack b)

  below : ∀ {A B : Set} k (f : Nat → A) (g : Nat → B) n → (n < k) ≡ true →
          split k f g n ≡ left (f n)
  below k f g n p rewrite p = refl

  atLeast : ∀ k n → (k + n < k) ≡ false
  atLeast zero n = refl
  atLeast (suc k) n = atLeast k n

  remove : ∀ k n → k + n - k ≡ n
  remove zero n = refl
  remove (suc k) n = remove k n

  atOrAbove : ∀ {A B : Set} k (f : Nat → A) (g : Nat → B) n →
              split k f g (k + n) ≡ right (g n)
  atOrAbove k f g n rewrite atLeast k n | remove k n = refl

  back : ∀ a (x : Tree (model a)) → pack a (rank (model a) x) ≡ x
  back single tt = refl
  back (double a) (left x) =
    below (size a) (pack a) (pack a) (rank (model a) x) (small (model a) x) ∙ cong left (back a x)
  back (double a) (right x) =
    atOrAbove (size a) (pack a) (pack a) (rank (model a) x) ∙ cong right (back a x)
  back (plus a b) (left x) =
    below (size a) (pack a) (pack b) (rank (model a) x) (small (model a) x) ∙ cong left (back a x)
  back (plus a b) (right y) =
    atOrAbove (size a) (pack a) (pack b) (rank (model b) y) ∙ cong right (back b y)

  -- The surrogate gap has no inhabitants of Scalar. The upper offset is 0xE000.
  point : Nat → Points.Point
  point = split 0xE000 (pack lower) (pack upper)

  restore : ∀ p → point (Points.code p) ≡ p
  restore (left x) = below 0xE000 (pack lower) (pack upper) (rank (model lower) x)
    (extend 0xD800 0x800 (rank (model lower) x) (small (model lower) x)) ∙ cong left (back lower x)
  restore (right y) = atOrAbove 0xE000 (pack lower) (pack upper) (rank (model upper) y) ∙
    cong right (back upper y)

encode : Scalar → Points.Point
encode s = Arithmetic.point (number s)

agrees : ∀ s → encode s ≡ Points.encode s
agrees s = cong Arithmetic.point (sym (Points.exact s)) ∙ Arithmetic.restore (Points.encode s)

payload : ∀ (xs : List Scalar) → mapList encode xs ≡ Literals.textTrees xs
payload [] = refl
payload (x ∷ xs) = cong₂ _∷_ (agrees x) (payload xs)

gap : mapList encode (scalar 0xD7FF yes ∷ scalar 0xE000 yes ∷ []) ≡
      left (right (right (right (ones 11)))) ∷ right (left (zeros 13)) ∷ []
gap = refl

last : encode (scalar 0x10FFFF yes) ≡ right (right (ones 20))
last = refl
