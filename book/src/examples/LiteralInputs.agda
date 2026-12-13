{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module LiteralInputs where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Unit using (⊤; tt)
open import RawTerms true
open import RawConversion true hiding (product)
open import RawDefinitions true
open import RawTyping true
open import RawEquality true using (Decide; yes; no)
open import RawExchange true using (meet-up-to-order; via; levels)
open import RawPreservation true using (retarget)
open import RawProjection true using (disjoint)
open import TypedExchange using (exchangeTyped)
open import RecordConversion using (absent; select)
open import RecordHeads using (Exposes; declaration; recordType; formedResult)

-- A convertible annotation and declaration must inhabit the same universe.
sameLevel : ∀ {Γ T R i j} → Valid Γ → Γ ⊢ T ∶ U i → Γ ⊢ R ∶ U j → In (env Γ) T R → i ≡ j
sameLevel g t r eq with meet-up-to-order (fullExpansion eq)
... | via left p right = levels (fullExpansion
  (unique (exchangeTyped g (formedResult g t left) p) (formedResult g r right)))

atDeclarationLevel : ∀ {Γ T R i j} → Valid Γ → Γ ⊢ T ∶ U i → Γ ⊢ R ∶ U j →
                     In (env Γ) T R → Γ ⊢ T ∶ U j
atDeclarationLevel g t r eq with sameLevel g t r eq
... | refl = t

-- The two tails may live under different but convertible assumptions.
sameKeys : ∀ {Γ Δ ks js R S i j} → Row on Γ ks R i → Row on Δ js S j →
           In (env Γ) R S → ks ≡ js
sameKeys emptyRow emptyRow _ = refl
sameKeys emptyRow (column _ _ _) eq with disjoint eq
... | ()
sameKeys (column _ _ _) emptyRow eq with disjoint (reverse eq)
... | ()
sameKeys (column {k} _ _ b) (column _ _ d) eq with splitRow eq
... | both refl (both _ tails) = cong (k ∷_) (sameKeys b d tails)

-- Check both directions before asking about any initializer's type.
covers : ∀ ks js → Decide (Covers ks js)
covers ks [] = yes (λ _ → none)
covers ks (k ∷ js) with absent k ks
... | yes a = no (λ h → impossible (h a))
  where
    impossible : Absent k (k ∷ js) → Empty
    impossible (miss n _) = n refl
... | no n with covers ks js
...   | no m = no (λ h → m (λ a → rest (h a)))
  where
    rest : ∀ {i} → Absent i (k ∷ js) → Absent i js
    rest (miss _ b) = b
...   | yes h = yes (λ a → miss (excludes a) (h a))
  where
    excludes : ∀ {i} → Absent i ks → i ≡ k → Empty
    excludes a refl = n a

Positions : List Nat → List Nat → Set
Positions js [] = ⊤
Positions js (k ∷ ks) = Both (Select k js) (Positions js ks)

positions : ∀ js ks → Decide (Positions js ks)
positions js [] = yes tt
positions js (k ∷ ks) with select k js
... | no n = no (λ { (both p _) → n p })
... | yes p with positions js ks
...   | no n = no (λ { (both _ q) → n q })
...   | yes q = yes (both p q)

selected : ∀ {Γ js xs ks R i} → Row on Γ ks R i → Entries on Γ js xs R → Positions js ks
selected emptyRow complete = tt
selected (column _ _ b) (value p x rest) = both p (selected (subRow (argument x) b) rest)

atKey : ∀ {Γ js xs k A B} (p : Select k js) → Entries on Γ js xs (RCons on k A B) →
        Both (Γ ⊢ pick p xs ∶ A) (Entries on Γ js xs (B [ pick p xs ]))
atKey {xs = xs} p (value q x rest) rewrite agrees p q xs = both x rest

annotation : ∀ {Γ js T xs A} → Γ ⊢ Rec on js T xs ∶ A → Formed Γ T
annotation (convert p _ _) = annotation p
annotation (literal′ _ t _ _ _) = atLevel _ t

shape : ∀ {Γ js T xs A} → Γ ⊢ Rec on js T xs ∶ A → Exposes Γ T recordType
shape (convert p _ _) = shape p
shape (literal′ h _ eq _ _) = declaration h eq

-- Refutation must cover derivations that used a different declaration.
inputs : ∀ {Γ ks R i js T xs A} → Row on Γ ks R i → In (env Γ) T R → Γ ⊢ Rec on js T xs ∶ A →
         Both (Covers ks js) (Entries on Γ js xs R)
inputs h eq (convert p _ _) = inputs h eq p
inputs h eq (literal′ h′ _ eq′ c es) with trans (reverse eq′) eq
... | p with sameKeys h′ h p
...   | refl = both c (retarget es h p)
