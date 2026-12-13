{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

open import Agda.Builtin.Bool using (Bool)
module RawProjection (records : Bool) where

open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawTerms records
open import RawConversion records
open import RawDefinitions records
open import RawTyping records
open import RawExchange records using (meet-up-to-order; via; fixedEnd)

nilSteps : ∀ {e t} → Steps (RNil e) t → t ≡ RNil e
nilSteps stop = refl
nilSteps (keep done then ps) = nilSteps ps

disjoint : ∀ {Γ e h k A B} → In Γ (RNil e) (RCons h k A B) → Empty
disjoint p with meet-up-to-order (fullExpansion p)
... | via a h b rewrite nilSteps a | fixedEnd h with consSteps b
...   | ()

-- The initializer and the projection can specialize different convertible tails.
advance : ∀ {Γ e h js xs k B D} T (p : Select k js) → In (assume Γ) B D →
          In Γ (B [ pick p xs ]) (D [ Get h k (Rec e js T xs) ])
advance {e = e} {h} {js} {xs} {k} {D = D} T p eq = trans (substIn (single (pick p xs)) (supply _) eq)
  (instances (single (pick p xs)) (single (Get h k (Rec e js T xs))) D
    (λ { zero → raw (back (step (projectβ p (stayFields xs)))) ; (suc _) → raw equal }))

Selection : Context → (js : List Nat) → Fields (slots js) → Nat → Term → Set
Selection Γ js xs k A = Σ (Select k js) (λ p → Γ ⊢ pick p xs ∶ A)

selected : ∀ {Γ e h js xs k R S A} T → Entries e Γ js xs R →
           Field h (Rec e js T xs) k S A → In (env Γ) R S → Formed Γ A →
           Selection Γ js xs k A
selected T complete head eq _ with disjoint eq
... | ()
selected T complete (next _) eq _ with disjoint eq
... | ()
selected T (value q v rest) head eq (atLevel _ a) with splitRow eq
... | both refl (both types _) = q , convert v a types
selected {xs = xs} T (value q v rest) (next f) eq a with splitRow eq
... | both refl (both _ tails) = selected T rest f (advance {xs = xs} T q tails) a

-- Peel conversions off the receiver. Its annotation must convert to the row
-- used for checking the entries and to the row used by the projection.
fromLiteral : ∀ {Γ e h js xs k R S T A} → Γ ⊢ Rec e js T xs ∶ R →
              Field h (Rec e js T xs) k S A → In (env Γ) R S → Formed Γ A →
              Selection Γ js xs k A
fromLiteral (convert r _ e) f eq a = fromLiteral r f (trans e eq) a
fromLiteral (literal′ _ _ e _ entries) f eq a = selected _ entries f (trans (reverse e) eq) a

projectionβ : ∀ {Γ e h js xs k T A} → Γ ⊢ Get h k (Rec e js T xs) ∶ A →
              Selection Γ js xs k A
projectionβ (convert t b eq) with projectionβ t
... | p , v = p , convert v b eq
projectionβ (get′ h r f) = fromLiteral r f (raw equal) (fieldFormed h (get′ h r) f)

computes : ∀ {Γ e h js xs k T A} → Γ ⊢ Get h k (Rec e js T xs) ∶ A →
           Σ Term (λ v → Both (One (Get h k (Rec e js T xs)) v) (Γ ⊢ v ∶ A))
computes t with projectionβ t
... | p , v = _ , both (contractGet p) v

preserves : ∀ {Γ e h js xs k T A} → Γ ⊢ Get h k (Rec e js T xs) ∶ A →
            (p : Select k js) → Γ ⊢ pick p xs ∶ A
preserves {xs = xs} t p with projectionβ t
... | q , v rewrite agrees p q xs = v
