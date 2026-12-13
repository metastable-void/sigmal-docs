{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module TableLevels where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawTerms true
open import RawConversion true using (U; Both; both; Select; pick)
open import RawTyping true using (Context; param; Field; head; next; hereP)
open import RawExchange true using (Permutes; invert)
open import LiteralExchange using (fields)
open import DeclarationCode using (Table; Code; index; module Rename)
open import NestedFields using (entry; lookup; fresh)
open import NestedTyping
open import NestedTransport using (weakerP; argument; subRow; renameRow)
open import WellFounded using (_≤_; z≤; transitive)
open import ReplayBudget using (leftBound; rightBound)
open import ByteRanges using (leastMax)
open import RecordFieldLevels using (antisymmetric)

bounded : ∀ {Γ ks R i r k A} → Valid Γ → Row on Γ ks R i →
          (∀ {l T} → Field on r l R T → Γ ⊢ Get on l r ∶ T) → Field on r k R A →
          Σ Nat (λ j → Both (j ≤ i) (Γ ⊢ A ∶ U j))
bounded g (column {i = i} {j} _ a _) t head = i , both (leftBound i j) a
bounded g (column {i = i} {j} _ _ d) t (next p)
  with bounded g (subRow (argument g (t head)) d) (λ q → t (next q)) p
... | k , both le a = k , both (transitive le (rightBound i j)) a

underBound : ∀ {Γ ks R i j r} → Valid Γ → Row on Γ ks R i →
             (∀ {k A m} → Γ ⊢ A ∶ U m → Field on r k R A →
              Both (m ≤ j) (Γ ⊢ Get on k r ∶ A)) → i ≤ j
underBound g emptyRow f = z≤
underBound g (column _ a d) f with f a head
... | both le t = leastMax le (underBound g (subRow (argument g t) d) (λ b h → f b (next h)))

-- The two fresh receivers can live in different contexts. Each
-- projection is checked against its own declaration.
SameLevels : ∀ {ks ls} → Context → Context → Fields (slots ks) → Fields (slots ls) → Set
SameLevels {ks} {ls} Γ Δ xs ys = ∀ {k m n A B} (p : Select k ks) (q : Select k ls) →
  Γ ⊢ A ∶ U m → Δ ⊢ B ∶ U n → Code A (pick p xs) → Code B (pick q ys) →
  Permutes (pick p xs) (pick q ys) → m ≡ n

Order : ∀ {ks ls} → Fields (slots ks) → Fields (slots ls) → Set
Order {ks} {ls} xs ys = Permutes (Rec on ks (RNil on) xs) (Rec on ls (RNil on) ys)

bound : ∀ {Γ Δ R S ks ls xs ys i j} → Valid Γ → Valid Δ → Row on Γ ks R i → Row on Δ ls S j →
        Table R ks xs → Table S ls ys → Order {ks} {ls} xs ys →
        SameLevels {ks} {ls} (param Γ R) (param Δ S) xs ys → i ≤ j
bound {Γ} {Δ} {R} {S} {ks} {ls} {xs} {ys} {i} {j} g h r s c d perm ih =
  underBound (param✓ g (table′ r)) row check
  where
    row : Row on (param Γ R) ks (ren suc R) i
    row = renameRow weakerP r

    other : Row on (param Δ S) ls (ren suc S) j
    other = renameRow weakerP s

    check : ∀ {k A m} → param Γ R ⊢ A ∶ U m → Field on (var 0) k (ren suc R) A →
            Both (m ≤ j) (param Γ R ⊢ Get on k (var 0) ∶ A)
    check a f with entry (Rename.table {suc} refl c) (index {0}) f
    ... | p , x with fields perm p
    ...   | q , eq with lookup (Rename.table {suc} refl d) (index {0}) q
    ...     | B , both l y with bounded (param✓ h (table′ s)) other (get′ other (variable′ hereP)) l
    ...       | _ , both le b rewrite fresh p xs | fresh q ys with ih p q a b x y eq
    ...         | refl = both le (get′ row (variable′ hereP) f)

levels : ∀ {Γ Δ R S ks ls xs ys i j} → Valid Γ → Valid Δ → Row on Γ ks R i → Row on Δ ls S j →
         Table R ks xs → Table S ls ys → Order {ks} {ls} xs ys →
         SameLevels {ks} {ls} (param Γ R) (param Δ S) xs ys → i ≡ j
levels g h r s c d perm ih = antisymmetric (bound g h r s c d perm ih)
  (bound h g s r d c (invert perm) (λ p q b a y x e → sym (ih q p a b x y (invert e))))
