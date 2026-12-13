{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordFieldLevels where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawTerms true
open import RawConversion true using (U; Both; both)
open import RawDefinitions true using (In; reverse)
open import RawTyping true
open import LiteralInputs using (sameLevel)
open import RecordCorrespondence using (Maps)
open import WellFounded using (_≤_; z≤; s≤; transitive)
open import ReplayBudget using (leftBound; rightBound)
open import ByteRanges using (leastMax)

bounded : ∀ {Γ ks R i r k A} → Row on Γ ks R i →
          (∀ {l T} → Field on r l R T → Γ ⊢ Get on l r ∶ T) → Field on r k R A →
          Σ Nat (λ j → Both (j ≤ i) (Γ ⊢ A ∶ U j))
bounded (column {i = i} {j} _ a _) t head = i , both (leftBound i j) a
bounded (column {i = i} {j} _ _ d) t (next p)
  with bounded (subRow (argument (t head)) d) (λ q → t (next q)) p
... | k , both le a = k , both (transitive le (rightBound i j)) a

underBound : ∀ {Γ ks R i j r} → Row on Γ ks R i →
             (∀ {k A m} → Γ ⊢ A ∶ U m → Field on r k R A →
              Both (m ≤ j) (Γ ⊢ Get on k r ∶ A)) → i ≤ j
underBound emptyRow f = z≤
underBound (column _ a d) f with f a head
... | both le t = leastMax le (underBound (subRow (argument t) d) (λ b h → f b (next h)))

-- Introduce x : S. Each next projection at R's field type is justified
-- by conversion from the corresponding projection of x at S.
bound : ∀ {Γ R S ks ls i j} → Valid Γ → Row on Γ ks R i → Row on Γ ls S j →
        Maps (env Γ) R S → i ≤ j
bound {Γ} {R} {S} {ks} {ls} {i} {j} g h d p = underBound (renameRow weakenP h) check
  where
    s : Row on (param Γ S) ls (ren suc S) j
    s = renameRow weakenP d

    check : ∀ {k A m} → param Γ S ⊢ A ∶ U m → Field on (var 0) k (ren suc R) A →
            Both (m ≤ j) (param Γ S ⊢ Get on k (var 0) ∶ A)
    check a f with p f
    ... | _ , both q eq with bounded s (get′ s (variable′ hereP)) q
    ...   | _ , both le b with sameLevel (param✓ g (table′ d)) a b eq
    ...     | refl = both le (convert (get′ s (variable′ hereP) q) a (reverse eq))

antisymmetric : ∀ {i j} → i ≤ j → j ≤ i → i ≡ j
antisymmetric z≤ z≤ = refl
antisymmetric (s≤ p) (s≤ q) = cong suc (antisymmetric p q)

levels : ∀ {Γ R S ks ls i j} → Valid Γ → Row on Γ ks R i → Row on Γ ls S j →
         Maps (env Γ) R S → Maps (env Γ) S R → i ≡ j
levels g h d p q = antisymmetric (bound g h d p) (bound g d h q)
