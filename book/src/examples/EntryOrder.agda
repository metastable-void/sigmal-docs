{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module EntryOrder (Entry : Set) where

open import Agda.Builtin.Sigma using (Σ; _,_)
open import FunctionTerms using (List; []; _∷_; _≡_; refl)

data Remove (entry : Entry) : List Entry → List Entry → Set where
  first : ∀ {rest} → Remove entry (entry ∷ rest) rest
  skip : ∀ {f xs ys} → Remove entry xs ys → Remove entry (f ∷ xs) (f ∷ ys)

-- These permutations act on already resolved input entries. The declaration
-- and its binders stay fixed.
data Order : List Entry → List Entry → Set where
  same : ∀ {xs} → Order xs xs
  swap : ∀ {f g xs} → Order (f ∷ g ∷ xs) (g ∷ f ∷ xs)
  under : ∀ {f xs ys} → Order xs ys → Order (f ∷ xs) (f ∷ ys)
  followedBy : ∀ {xs ys zs} → Order xs ys → Order ys zs → Order xs zs

empty-stays : ∀ {xs} → Order [] xs → [] ≡ xs
empty-stays same = refl
empty-stays (followedBy p q) with empty-stays p
... | refl = empty-stays q

-- Removing the same entry on both sides leaves a permutation of the rest.
move-entry : ∀ {f xs ys zs} → Order xs zs → Remove f xs ys →
             Σ (List Entry) (λ ws → Σ (Remove f zs ws) (λ _ → Order ys ws))
move-entry same p = _ , p , same
move-entry swap first = _ , skip first , same
move-entry swap (skip first) = _ , first , same
move-entry swap (skip (skip p)) = _ , skip (skip p) , swap
move-entry (under q) first = _ , first , q
move-entry (under q) (skip p) with move-entry q p
... | _ , new , rest = _ , skip new , under rest
move-entry (followedBy q s) p with move-entry q p
... | _ , mid , before with move-entry s mid
...   | _ , new , after = _ , new , followedBy before after

-- A second selection still names the same entry in the original list.
reinsert : ∀ {x y xs ys zs} → Remove x xs ys → Remove y ys zs →
           Σ (List Entry) (Remove y xs)
reinsert first q = _ , skip q
reinsert (skip p) first = _ , first
reinsert (skip p) (skip q) with reinsert p q
... | _ , r = _ , skip r
