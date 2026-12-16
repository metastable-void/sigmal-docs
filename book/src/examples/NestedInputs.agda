{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module NestedInputs where

open import Agda.Builtin.Bool using (true)
open import RawTerms true
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import RawDefinitions true using (dropRaised)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawConversion true using (U; Both; both; Absent; none; miss; Empty; Select; first; skip;
  projectβ; stayFields; singleStep; stay)
open import RawEquality true using (Decide; yes; no; natEq)
open import RawTyping true using (env; Covers; Field; head; next; subField)
open import RecordConversion using (absent)
open import RecordReduction using (Distinct; empty; extend; later-key)
open import RecordHeads using (recordType)
open import CheckedCodes using (module Encoding)
open import NestedFields using (distinct; matches; generic; entry)
open import NestedTyping
open import NestedApplications using (In; reverse; compose)
open import NestedTransport using (argument; subRow)
open import NestedPreservation using (retarget; one)
open import NestedProjection using (selected; found)
open import NestedReduction using (validType)
open import NestedHeads using (Exposes; declaration; asRow)
open Encoding In using (expandedRow; encode) renaming (declaration to table)

position : ∀ {ks k} → Distinct ks → (Absent k ks → Empty) → Select k ks
position empty f with f none
... | ()
position {k = k} (extend {j} n d) f with natEq k j
... | yes refl = first refl n
... | no h = skip h (position d (λ a → f (miss h a)))

-- Equality of key sets, without an equality of their written orders.
covers : ∀ {Γ R S ks ls i j} → Valid Γ → Row on Γ ks R i → Row on Γ ls S j →
         In (env Γ) R S → Covers ls ks
covers {ks = ks} g r s eq {k} missing with absent k ks
... | yes n = n
... | no n with expandedRow g r | expandedRow g s
...   | _ , h | _ , d with matches h d (generic h d eq) (position (distinct h) n)
...     | q , _ with later-key missing q refl
...       | ()

shape : ∀ {Γ js T xs A} → Γ ⊢ Rec on js T xs ∶ A → Exposes Γ T recordType
shape (literal′ h t eq _ _) = declaration h t eq
shape (convert p _ _) = shape p

requires : ∀ {Γ r T k A} → Valid Γ → Γ ⊢ r ∶ T → Γ ⊢ Get on k r ∶ A → Exposes Γ T recordType
requires g t (convert p _ _) = requires g t p
requires g t (get′ {on} h s _) = asRow g (validType g t) h (unique g t s)

impossible : ∀ {Γ r k R ks i A} → Valid Γ → Row on Γ ks R i → Γ ⊢ r ∶ R →
             Absent k ks → Γ ⊢ Get on k r ∶ A → Empty
impossible g h t n (convert p _ _) = impossible g h t n p
impossible g h t n (get′ {on} d u f) with table d | encode u
... | _ , b | _ , c with entry b c f
...   | p , _ = later-key (covers g d h (unique g u t) n) p refl

-- Search the written tail under its binder. When leaving it, put the
-- earlier projection into the selected type and restore the receiver.
past : ∀ r j {k B A} → Field on (ren suc r) k B A →
       Field on r k (B [ Get on j r ]) (A [ Get on j r ])
past r j p with subField (single (Get on j r)) p
... | q rewrite dropRaised (Get on j r) r = q

select : ∀ r k R → Maybe (Σ Term (Field on r k R))
select r k (RCons on j A B) with natEq k j
... | yes refl = just (A , head)
... | no n with select (ren suc r) k B
...   | nothing = nothing
...   | just (D , f) = just (D [ Get on j r ] , next (past r j f))
select r k _ = nothing

missingKey : ∀ {Γ R ks i} r k → Row on Γ ks R i → select r k R ≡ nothing → Absent k ks
missingKey r k emptyRow _ = none
missingKey r k (column {j} {B = B} _ _ b) failed with natEq k j | failed
... | yes refl | ()
... | no n | p with select (ren suc r) k B in q | p
...   | just _ | ()
...   | nothing | _ = miss n (missingKey (ren suc r) k b q)

projectAt : ∀ {Γ r T} → Valid Γ → Γ ⊢ r ∶ T → ∀ k → Exposes Γ T recordType →
            Decide (Σ Term (λ A → Γ ⊢ Get on k r ∶ A))
projectAt {r = r} g t k (declaration {R = R} h _ eq) with select r k R in p
... | just (A , f) = yes (A , get′ h (convert t (table′ h) eq) f)
... | nothing = no (λ { (_ , u) → impossible g h (convert t (table′ h) eq) (missingKey r k h p) u })

-- Projection types mention the whole literal. Entry checking inserts
-- each initializer instead. The projection step relates these two tails.
rebuild : ∀ {Γ js xs ks R i T} → Valid Γ → Row on Γ ks R i →
          (∀ {k A m} → Γ ⊢ A ∶ U m → Field on (Rec on js T xs) k R A →
                       Γ ⊢ Get on k (Rec on js T xs) ∶ A) →
          Entries on Γ js xs R
rebuild g emptyRow typed = complete
rebuild {xs = xs} g (column {B = B} _ a d) typed with typed a head
... | t with selected g t
...   | found q x p =
  let v = convert x a p in
  value q v (retarget g
    (rebuild g (subRow (argument g t) d) (λ b f → typed b (next f)))
    (subRow (argument g v) d) (one (singleStep (stay B) (projectβ q (stayFields xs)))))

-- Refutation must exclude an introduction using any other presentation.
inputs : ∀ {Γ ks R i js T xs A} → Valid Γ → Row on Γ ks R i → In (env Γ) T R →
         Γ ⊢ Rec on js T xs ∶ A → Both (Covers ks js) (Entries on Γ js xs R)
inputs g h eq (convert p _ _) = inputs g h eq p
inputs g h eq lit@(literal′ {on} d _ e c _) = both
  (λ n → c (covers g d h (compose (reverse e) eq) n))
  (rebuild g h (λ _ → get′ h (convert lit (table′ h) eq)))
