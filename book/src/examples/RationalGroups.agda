{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RationalGroups where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import WellFounded using (N; zero; suc; _≡_; refl; gcd; module DivisionEquation)
open DivisionEquation using (multiple; _+_; cong)
open import GreatestDivisor using (_∙_; sym; suc-left; zero-product; Greatest; gcd-correct; Coprime)
open import RationalReduction using (coprime-quotients)
open import RationalLiteral using (Signed; nonnegative; negative; magnitude; valid;
                                   valid-complete; reduced)
open import ComplexDivision using (swap-proof)

-- The second field counts steps left before the one that completes the group.
Count = Σ N (λ _ → N)

step : N → Count → Count
step k (g , zero) = suc g , k
step k (g , suc j) = g , j

count : N → N → Count
count k zero = zero , k
count k (suc n) = step k (count k n)

finish : ∀ k g n i → count k n ≡ (g , i) → count k (n + i) ≡ (g , zero)
finish k g n zero eq = eq
finish k g n (suc i) eq =
  cong (count k) (sym (suc-left n i)) ∙ finish k g (suc n) i (cong (step k) eq)

complete : ∀ k g → count k (multiple (suc k) g) ≡ (g , k)
complete k zero = refl
complete k (suc g) = cong (step k) (finish k g (multiple (suc k) g) k (complete k g))

pred : N → N
pred zero = zero
pred (suc k) = k

quotient : N → N → N
quotient k n = fst (count k n)

restore : Signed → N → Signed
restore (nonnegative _) n = nonnegative n
restore (negative _) zero = nonnegative zero
restore (negative _) (suc n) = negative n

size : ∀ p n → magnitude (restore p n) ≡ n
size (nonnegative _) n = refl
size (negative _) zero = refl
size (negative _) (suc n) = refl

-- This is exactly the test used by pack after restoring the numerator's sign.
guard : Signed → N → N → N → Set
guard p a b d =
  valid (restore p (quotient (pred d) a)) (quotient (pred d) b) ≡ true

coprime : ∀ p u v k → Greatest (multiple (suc k) u) (multiple (suc k) (suc v)) (suc k) →
          guard p (multiple (suc k) u) (multiple (suc k) (suc v)) (suc k)
coprime p u v k greatest rewrite complete k u | complete k (suc v) =
  valid-complete (restore p u) (suc v) (reduced proof)
  where
  proof : Coprime (magnitude (restore p u)) (suc v)
  proof rewrite size p u = coprime-quotients k u (suc v) greatest

factors : ∀ p a b d u v → multiple d u ≡ a → multiple d v ≡ suc b →
          Greatest a (suc b) d → guard p a (suc b) d
factors p a b zero u v _ eq _ with sym (zero-product v) ∙ eq
... | ()
factors p a b (suc k) u zero _ () _
factors p ._ ._ (suc k) u (suc v) refl refl greatest = coprime p u v k greatest

after-reduction : ∀ p b → guard p (magnitude p) (suc b) (gcd (magnitude p) (suc b))
after-reduction p b with gcd-correct (magnitude p) (suc b)
... | greatest with Greatest.left greatest | Greatest.right greatest
...   | u , left | v , right = factors p _ b _ u v left right greatest

-- A nonzero reciprocal calls pack with the two magnitudes exchanged.
after-swap : ∀ p a b → valid (restore p (suc a)) (suc b) ≡ true →
             valid (restore p (suc b)) (suc a) ≡ true
after-swap (nonnegative _) a b = swap-proof a b
after-swap (negative _) a b = swap-proof a b
