{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ResidueWidths where

open import Agda.Builtin.Int using (Int; pos; negsuc)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import FunctionTerms using (cong; sym; _∙_)
open import WellFounded using (N; zero; suc; _≤_; z≤; s≤; _<_; reflexive; predecessors; less?;
                             Option; none; some; Remainder; remainder; _≡_; refl)
open WellFounded.DivisionEquation using (_+_; multiple)
open import OptionWire using (Fin)
open import IntegerConversions using (magnitude; within; recognize; justValue)
open import VectorLookup using (module CheckedPositions)
open CheckedPositions using (beforeEnd)
open import SignedResidues using (residue; lowBits; positiveEquation; negativeEquation;
                                 mask; powerOfTwo; doubles; zeroLeft; succLeft; assoc; indexValue)

-- Work with a positive modulus, written suc k.
rem : N → N → N
rem k n = Remainder.value (remainder n k)

advance : N → N → N
advance k r with less? (suc r) (suc k)
... | none = zero
... | some _ = suc r

step-rem : ∀ k n → rem k (suc n) ≡ advance k (rem k n)
step-rem k n with remainder n k
... | r with less? (suc (Remainder.value r)) (suc k)
...   | none = refl
...   | some _ = refl

less-found : ∀ {a b} → a < b → Σ (a < b) (λ p → less? a b ≡ some p)
less-found {zero} {suc b} _ = s≤ z≤ , refl
less-found {suc a} {suc b} (s≤ p) with less-found p
... | q , eq rewrite eq = s≤ q , refl

advance-below : ∀ {r k} → r < k → advance k r ≡ suc r
advance-below p with less-found p
... | q , eq rewrite eq = refl

weaken-bound : ∀ {a b} → suc a ≤ b → a ≤ b
weaken-bound {zero} (s≤ _) = z≤
weaken-bound {suc _} (s≤ p) = s≤ (weaken-bound p)

in-range : ∀ k n → n ≤ k → rem k n ≡ n
in-range k zero p = refl
in-range k (suc n) p = step-rem k n ∙
  (cong (advance k) (in-range k n (weaken-bound p)) ∙ advance-below p)

no-less-self : ∀ a → less? a a ≡ none
no-less-self zero = refl
no-less-self (suc a) rewrite no-less-self a = refl

wraps : ∀ k → advance k k ≡ zero
wraps k rewrite no-less-self k = refl

Period : N → N → Set
Period k d = ∀ x → rem k (d + x) ≡ rem k x

one-period : ∀ k → Period k (suc k)
one-period k zero = step-rem k k ∙ (cong (advance k) (in-range k k (reflexive k)) ∙ wraps k)
one-period k (suc x) = step-rem k (suc k + x) ∙
                        (cong (advance k) (one-period k x) ∙ sym (step-rem k x))

add-periods : ∀ {k a b} → Period k a → Period k b → Period k (a + b)
add-periods {k} {a} {b} pa pb x = cong (rem k) (assoc a b x) ∙ (pa (b + x) ∙ pb x)

wide-period : ∀ w extra → Period (mask w) (powerOfTwo (w + extra))
wide-period w zero = one-period (mask w)
wide-period w (suc extra) rewrite doubles (w + extra) =
  add-periods {k = mask w} {a = powerOfTwo (w + extra)} {b = powerOfTwo (w + extra)}
              (wide-period w extra) (wide-period w extra)

multiple-period : ∀ {k d} → Period k d → (q : N) → Period k (multiple d q)
multiple-period {k} pd zero x = cong (rem k) (zeroLeft x)
multiple-period {k} {d} pd (suc q) =
  add-periods {k} {multiple d q} {d} (multiple-period {k} {d} pd q) pd

positive-value : ∀ k n → magnitude (residue (pos n) k) ≡ rem k n
positive-value k n = indexValue (predecessors (Remainder.smaller (remainder n k)))

comm : ∀ a b → a + b ≡ b + a
comm a zero = sym (zeroLeft a)
comm a (suc b) = cong suc (comm a b) ∙ sym (succLeft b a)

exchange : ∀ a b c → (a + b) + c ≡ (a + c) + b
exchange a b c = assoc a b c ∙ (cong (a +_) (comm b c) ∙ sym (assoc a c b))

-- Adding suc j leaves the residue modulo suc k unchanged. This also holds
-- for a negative input: both quotient equations give a common natural number.
compose : ∀ k j → Period k (suc j) → ∀ z →
          rem k (magnitude (residue z j)) ≡ magnitude (residue z k)
compose k j period (pos n) with positiveEquation n j
... | q , eq =
  sym (multiple-period {k} {suc j} period q (magnitude (residue (pos n) j))) ∙
  (cong (rem k) eq ∙ sym (positive-value k n))
compose k j period (negsuc n) with negativeEquation n k | negativeEquation n j
... | q , small | h , wide =
  sym (multiple-period {k} {suc k} (one-period k) (suc q) largeR) ∙
  (cong (rem k) common ∙ (multiple-period {k} {suc j} period (suc h) smallR ∙
                           in-range k smallR (predecessors (beforeEnd (residue (negsuc n) k)))))
  where
    smallR = magnitude (residue (negsuc n) k)
    largeR = magnitude (residue (negsuc n) j)
    common : multiple (suc k) (suc q) + largeR ≡ multiple (suc j) (suc h) + smallR
    common = cong (_+ largeR) (sym small) ∙
             (exchange (suc n) smallR largeR ∙ cong (_+ smallR) wide)

same-index : ∀ {n} (a b : Fin n) → magnitude a ≡ magnitude b → a ≡ b
same-index {n} a b eq = justValue (sym (recognize a) ∙ (cong (within n) eq ∙ recognize b))

low-after-wide : ∀ w extra (p : zero < w) (q : zero < (w + extra)) z →
  lowBits w p (pos (magnitude (lowBits (w + extra) q z))) ≡ lowBits w p z
low-after-wide w extra p q z = same-index _ _
  (positive-value (mask w) (magnitude (lowBits (w + extra) q z)) ∙
   compose (mask w) (mask (w + extra)) (wide-period w extra) z)

five-after-eight : magnitude (lowBits 5 (s≤ z≤) (pos (magnitude (lowBits 8 (s≤ z≤) (negsuc 0))))) ≡ 31
five-after-eight = cong magnitude (low-after-wide 5 3 (s≤ z≤) (s≤ z≤) (negsuc 0))
