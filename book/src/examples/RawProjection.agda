{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

open import Agda.Builtin.Bool using (Bool)
module RawProjection (records : Bool) where

open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawTerms records
open import RawConversion records
open import RawDefinitions records
open import RawTyping records
import RawRecordTransport records as Transport
open import RawExchange records using (meet-up-to-order; via; fixedEnd)

nilSteps : ∀ {e t} → Steps (RNil e) t → t ≡ RNil e
nilSteps stop = refl
nilSteps (keep done then ps) = nilSteps ps

disjoint : ∀ {Γ e h k A B} → In Γ (RNil e) (RCons h k A B) → Empty
disjoint p with meet-up-to-order (fullExpansion p)
... | via a h b rewrite nilSteps a | fixedEnd h with consSteps b
...   | ()

instantiateEq : ∀ {Γ a b} (t : Term) → In Γ a b → In Γ (t [ a ]) (t [ b ])
instantiateEq {Γ} {a} {b} t p = instances (single a) (single b) t same
  where
    same : ∀ i → In Γ (single a i) (single b i)
    same zero = p
    same (suc i) = raw equal

module Basic {Γ : Context} = Transport.Using In Γ (λ q → q) reverse trans disjoint splitRow
  (λ x → substIn (single x) (supply x)) (λ t → instantiateEq t)
  (λ x → subRow (argument x)) fieldFormed
open Basic public using (advance; selected; fromLiteral; projectionβ; preserves)

Selection : Context → (js : List Nat) → Fields (slots js) → Nat → Term → Set
Selection Γ = Basic.Selection {Γ}

computes : ∀ {Γ e h js xs k T A} → Γ ⊢ Get h k (Rec e js T xs) ∶ A →
           Σ Term (λ v → Both (One (Get h k (Rec e js T xs)) v) (Γ ⊢ v ∶ A))
computes t with projectionβ t
... | p , v = _ , both (contractGet p) v
