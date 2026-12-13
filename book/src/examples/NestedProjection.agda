{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module NestedProjection where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawTerms true
open import RawConversion true using
  (U; Both; both; stop; _then_; Select; pick; pickWalk; agrees; projectβ; stayFields)
open import RawTyping true using (Context; env; Field; head; next; subField)
open import RawDefinitions true using (expand)
open import CheckedCodes using (module Encoding)
open import DeclarationCode using (Table; add; Code; plain; read; empty; _∷′_; record′; module Substitute)
open import DeclarationSteps using (singleCode)
open import NestedConversion using (Meets; join)
open import NestedApplications using (In; compose; reverse; specialize)
open import NestedFields using (correspond)
open import NestedTyping
open Encoding In

data Selected (Γ : Context) (js : List Nat) (xs : Fields (slots js)) (k : Nat) (A : Term) : Set where
  found : ∀ {B} (p : Select k js) → Γ ⊢ pick p xs ∶ B → Meets (sub (expand (env Γ)) B) A →
          Selected Γ js xs k A

transfer : ∀ {Γ js xs k A B} → Selected Γ js xs k A → Meets A B → Selected Γ js xs k B
transfer (found p v h) q = found p v (compose h q)

module Walk {Γ js T xs z} (g : Valid Γ)
  (c : Code (sub (expand (env Γ)) (Rec on js T xs)) z) where
  σ = expand (env Γ)
  r = sub σ (Rec on js T xs)

  projects : ∀ {j y} (p : Select j js) → Code (sub σ (pick p xs)) y →
             Meets (Get on j r) (sub σ (pick p xs))
  projects p d rewrite pickWalk terms σ p xs refl =
    join (projectβ p (stayFields _) then stop) d stop d stop

  -- Check the recorded initializers in the order used at introduction.
  -- Each earlier value and its projection give convertible tail types.
  select : ∀ {R S ks ys k A} → Entries on Γ js xs R → sub σ R ≡ S → Table S ks ys →
           Field on r k S A → Selected Γ js xs k A
  select (value p v _) refl (add _ a _) head = found p v (reflAt (_ , a))
  select (value {B = B} p v es) refl (add _ _ d) (next f) with expandedTerm g v
  ... | _ , b with correspond (Substitute.table (singleCode (plain read (c ∷′ empty))) d)
       (Substitute.table (singleCode b) d) c (specialize (reflAt (_ , record′ d)) (projects p b)) f
  ...   | _ , both q h = transfer
    (select es (subSingle σ B (pick p xs)) (Substitute.table (singleCode b) d) q) (reverse h)

-- Peel conversions until we reach the row chosen at introduction.
selectLiteral : ∀ {Γ js T xs R S ls j k A} → Valid Γ → Row on Γ ls S j →
                Γ ⊢ Rec on js T xs ∶ R → In (env Γ) R S → Field on (Rec on js T xs) k S A →
                Selected Γ js xs k (sub (expand (env Γ)) A)
selectLiteral g s (convert r _ h) eq f = selectLiteral g s r (compose h eq) f
selectLiteral {Γ} {T = T} g s r@(literal′ {on} h _ a _ es) eq f
  with expandedRow g h | expandedRow g s | expandedTerm g r
... | _ , d | _ , b | _ , c with correspond b d c (compose (reverse eq) a) (subField (expand (env Γ)) f)
...   | _ , both q m = transfer (Walk.select {T = T} g c es refl d q) (reverse m)

selected : ∀ {Γ js T xs k A} → Valid Γ → Γ ⊢ Get on k (Rec on js T xs) ∶ A →
           Selected Γ js xs k (sub (expand (env Γ)) A)
selected g (convert t _ p) = transfer (selected g t) p
selected g (get′ {on} h r f) = selectLiteral g h r (self g (table′ h)) f

preserves : ∀ {Γ js T xs k A i} → Valid Γ → Γ ⊢ Get on k (Rec on js T xs) ∶ A →
            Γ ⊢ A ∶ U i → (p : Select k js) → Γ ⊢ pick p xs ∶ A
preserves {xs = xs} g t a p with selected g t
... | found q v h rewrite agrees p q xs = convert v a h
