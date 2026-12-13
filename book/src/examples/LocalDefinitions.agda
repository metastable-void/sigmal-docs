{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module LocalDefinitions where

open import Agda.Builtin.Bool using (false)
open import RawTerms false
open import RawConversion false
open import RawExchange false using
  (Converts; reduces; swaps; backwards; follows; Across; Pairs; node′; leaf; _∥_; nil)
open import RawDefinitions false public hiding (FromCons; parts; consSteps; splitRow; mapBoth; direct;
                                                renameAll; substAll; fullExpansion; fromFull)
import RawDefinitions false as D

private
  -- Without a literal node every exchange fixes the term.
  mutual
    fixedTerm : ∀ {t u} → Across t u → t ≡ u
    fixedTerm leaf = refl
    fixedTerm (node′ p) rewrite fixedFields p = refl

    fixedFields : ∀ {ds} {xs ys : Fields ds} → Pairs xs ys → xs ≡ ys
    fixedFields nil = refl
    fixedFields (x ∥ xs) rewrite fixedTerm x | fixedFields xs = refl

  ordinary : ∀ {t u} → Converts t u → t ≈ u
  ordinary (reduces p) = p
  ordinary (swaps p) = equality (fixedTerm p)
  ordinary (backwards p) = back (ordinary p)
  ordinary (follows p q) = chain (ordinary p) (ordinary q)

expanded : ∀ {Γ t u} → In Γ t u → sub (expand Γ) t ≈ sub (expand Γ) u
expanded p = ordinary (D.fullExpansion p)

fromExpanded : ∀ {Γ t u} → sub (expand Γ) t ≈ sub (expand Γ) u → In Γ t u
fromExpanded p = D.fromFull (reduces p)
