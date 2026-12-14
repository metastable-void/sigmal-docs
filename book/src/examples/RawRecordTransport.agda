{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

open import Agda.Builtin.Bool using (Bool)
module RawRecordTransport (records : Bool) where

open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawTerms records
open import RawConversion records using (Both; both; Empty; Select; pick; agrees; equal; step; projectβ; stayFields)
open import RawDefinitions records using (Env; In; assume; raw)
open import RawTyping records using (Context; param; env; Field; head; next; module Judgments)

-- The same walk checks dependent fields with and without arithmetic.
module Using (C : Env → Term → Term → Set) (Γ : Context)
    (ordinary : ∀ {t u} → In (env Γ) t u → C (env Γ) t u)
    (reverse : ∀ {t u} → C (env Γ) t u → C (env Γ) u t)
    (trans : ∀ {t u v} → C (env Γ) t u → C (env Γ) u v → C (env Γ) t v)
    (disjoint : ∀ {e h k A B} → C (env Γ) (RNil e) (RCons h k A B) → Empty)
    (splitRow : ∀ {e h k j A B P Q} → C (env Γ) (RCons e k A B) (RCons h j P Q) →
      Both (k ≡ j) (Both (C (env Γ) A P) (C (assume (env Γ)) B Q)))
    (supply : ∀ {B Q} x → C (assume (env Γ)) B Q → C (env Γ) (B [ x ]) (Q [ x ]))
    (fill : ∀ t {x y} → C (env Γ) x y → C (env Γ) (t [ x ]) (t [ y ]))
    (specialize : ∀ {e ks A B x i} → Judgments._⊢_∶_ C Γ x A →
      Judgments.Row C e (param Γ A) ks B i → Judgments.Row C e Γ ks (B [ x ]) i)
    (fieldFormed : ∀ {e ks R i r k A} → Judgments.Row C e Γ ks R i →
      (∀ {j B} → Field e r j R B → Judgments._⊢_∶_ C Γ (Get e j r) B) →
      Field e r k R A → Judgments.Formed C Γ A) where
  open Judgments C

  -- When an initializer changes, its successors see a convertible row.
  retarget : ∀ {e h js xs R S ks i} → Entries e Γ js xs R → Row h Γ ks S i →
             C (env Γ) R S → Entries h Γ js xs S
  retarget complete emptyRow eq = complete
  retarget complete (column _ _ _) eq with disjoint eq
  ... | ()
  retarget (value _ _ _) emptyRow eq with disjoint (reverse eq)
  ... | ()
  retarget (value p x rest) (column _ a b) eq with splitRow eq
  ... | both refl (both types tails) =
    let y = convert x a types in
    value p y (retarget rest (specialize y b) (supply _ tails))

  -- A new receiver specializes each later field by its own projections.
  follow : ∀ {e r s ks R S i k A} → Field e r k R A → Row e Γ ks S i →
           (∀ {j B} → Field e s j S B → Γ ⊢ Get e j s ∶ B) →
           C (env Γ) R S → C (env Γ) r s →
           Σ Term (λ B → Both (Field e s k S B) (C (env Γ) A B))
  follow head emptyRow eq p q with disjoint (reverse p)
  ... | ()
  follow (next _) emptyRow eq p q with disjoint (reverse p)
  ... | ()
  follow head (column _ _ _) typed p q with splitRow p
  ... | both refl (both types _) = _ , both head types
  follow {e} {r} (next {j} f) (column {B = B} _ _ b) typed p q with splitRow p
  ... | both refl (both _ tails)
    with follow f (specialize (typed head) b) (λ g → typed (next g))
      (trans (supply (Get e j r) tails) (fill B (fill (Get e j (var 0)) q))) q
  ...   | _ , both g eq = _ , both (next g) eq

  -- The initializer and the projection can specialize different convertible tails.
  projection : ∀ {e h k js T xs} (a : Select k js) →
    C (env Γ) (Get h k (Rec e js T xs)) (pick a xs)
  projection a = ordinary (raw (step (projectβ a (stayFields _))))

  advance : ∀ {e h js xs k B D} T (p : Select k js) → C (assume (env Γ)) B D →
    C (env Γ) (B [ pick p xs ]) (D [ Get h k (Rec e js T xs) ])
  advance {e} {h} {js} {xs} {k} {D = D} T p eq = trans (supply (pick p xs) eq)
    (fill D (reverse (projection {e} {h} {k} {js} {T} {xs} p)))

  Selection : (js : List Nat) → Fields (slots js) → Nat → Term → Set
  Selection js xs k A = Σ (Select k js) (λ p → Γ ⊢ pick p xs ∶ A)

  selected : ∀ {e h js xs k R S A} T → Entries e Γ js xs R →
             Field h (Rec e js T xs) k S A → C (env Γ) R S → Formed Γ A →
             Selection js xs k A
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
  fromLiteral : ∀ {e h js xs k R S T A} → Γ ⊢ Rec e js T xs ∶ R →
                Field h (Rec e js T xs) k S A → C (env Γ) R S → Formed Γ A →
                Selection js xs k A
  fromLiteral (convert r _ e) f eq a = fromLiteral r f (trans e eq) a
  fromLiteral (literal′ _ _ e _ entries) f eq a = selected _ entries f (trans (reverse e) eq) a

  projectionβ : ∀ {e h js xs k T A} → Γ ⊢ Get h k (Rec e js T xs) ∶ A →
                Selection js xs k A
  projectionβ (convert t b eq) with projectionβ t
  ... | p , v = p , convert v b eq
  projectionβ (get′ h r f) = fromLiteral r f (ordinary (raw equal)) (fieldFormed h (get′ h r) f)

  preserves : ∀ {e h js xs k T A} → Γ ⊢ Get h k (Rec e js T xs) ∶ A →
              (p : Select k js) → Γ ⊢ pick p xs ∶ A
  preserves {xs = xs} t p with projectionβ t
  ... | q , v rewrite agrees p q xs = v
