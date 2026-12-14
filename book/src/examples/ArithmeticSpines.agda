{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ArithmeticSpines where

open import Agda.Builtin.Bool using (true)
open import RawTerms true
open import RawConversion true using (Both; both; equal)
open import RawTyping true using (Context; env; param; Valid; lookupUnique)
import RawDefinitions true as D
open import ArithmeticScope using (Prefix; placed; module With)
open import ArithmeticSubstitution using (module Under)
import ArithmeticProducts as P
open import ArithmeticSeparation using (Spine; named; annotated; appliedTo)
import FunctionTerms as F
import ArithmeticConversion as A

module Using (Law : F.Term → F.Term → Set) (match : P.Fits Law) where
  open P.Using Law match using (products)
  open With Law
  open Under Law using (formed; known)

  module In (k : Nat) (Γ : Context) (p : Prefix k Γ) (g : Valid Γ) where
    private
      module C = A.Closure Law (env Γ) (placed k)

      back : ∀ {t u} → Compare (env Γ) t u → Compare (env Γ) u t
      back q = scoped k Γ p refl (C.reverse (recover k Γ p q))

      chain : ∀ {t u v} → Compare (env Γ) t u → Compare (env Γ) u v → Compare (env Γ) t v
      chain r s = scoped k Γ p refl (C.trans (recover k Γ p r) (recover k Γ p s))

      left : ∀ {X Y : Set} → Both X Y → X
      left (both x _) = x

      right : ∀ {X Y : Set} → Both X Y → Y
      right (both _ y) = y

    -- The derivation may change the type at any intermediate application.
    unique : ∀ {t A B} → Spine t → Γ J.⊢ t ∶ A → Γ J.⊢ t ∶ B → Compare (env Γ) A B
    unique n (J.convert a _ r) b = chain (back r) (unique n a b)
    unique n a (J.convert b _ r) = chain (unique n a b) r
    unique () (J.table′ J.emptyRow) _
    unique () (J.table′ (J.column _ _ _)) _
    unique (named i) (J.variable′ a) (J.variable′ b) = ordinary (D.raw (D.equality (lookupUnique a b)))
    unique annotated (J.lambda _ _ _) (J.lambda _ _ _) = ordinary (D.raw equal)
    unique (appliedTo h) (J.apply′ {A} {B} {a = x} f _) (J.apply′ {P} {Q} u _) =
      move (suc k) k (param Γ A) Γ (single x) p p (D.supply x) (λ _ → refl)
        (right (products k Γ p {A} {B} {P} {Q} (unique h f u)))

    result : ∀ {t A} → Γ J.⊢ t ∶ A → J.Formed Γ A
    result = formed k p (known g)

    first : ∀ {f x A B C} → Spine f → Γ J.⊢ f ∶ Pi A B → Γ J.⊢ App f x ∶ C → Γ J.⊢ x ∶ A
    first h f (J.convert t _ _) = first h f t
    first h f (J.apply′ u a) = J.convert a (J.Formed.formation (left (J.productParts
      (J.Formed.formation (result f))))) (left (products k Γ p (unique h u f)))

    atType : ∀ {t u A B} → Spine t → Γ J.⊢ t ∶ A → Γ J.⊢ u ∶ A → Γ J.⊢ t ∶ B → Γ J.⊢ u ∶ B
    atType h t u q = J.convert u (J.Formed.formation (result q)) (unique h t q)
