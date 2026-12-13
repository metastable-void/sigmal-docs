{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module CompareAliases where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawTerms true
open import RawConversion true using (U; both; equal)
open import RawDefinitions true using (In; raw; reverse; trans)
open import RawTyping true
open import RawChecking true using (module Requests)
open Requests
open import RecordHeads using (Exposes; declaration; recordType)
open import RecordCorrespondence using (fixed; compose; changeAnnotation; copy)
open import RecordReduction using (rebuild)
open import CompareDeclarations using (Agree; compare)
open import RecordFieldLevels using (levels)
open import LiteralInputs using (inputs; sameLevel; atDeclarationLevel)

-- This asks whether both types expose matching records. It makes no
-- decision about equality of two types with other heads.
data Match (Γ : Context) (T V : Term) : Set where
  matched : ∀ {R S ks ls i j} →
            Row on Γ ks R i → In (env Γ) T R → Row on Γ ls S j → In (env Γ) V S →
            Agree (env Γ) R S → Match Γ T V

left : ∀ {Γ T V} → Match Γ T V → Exposes Γ T recordType
left (matched h a _ _ _) = declaration h a

right : ∀ {Γ T V} → Match Γ T V → Exposes Γ V recordType
right (matched _ _ d b _) = declaration d b

-- Transport a hypothetical witness to the representatives actually found.
chosen : ∀ {Γ ks ls i j R S T V} →
         Row on Γ ks R i → In (env Γ) T R → Row on Γ ls S j → In (env Γ) V S →
         Match Γ T V → Agree (env Γ) R S
chosen {R = R} {S} h a d b (matched {R′} {S′} h′ a′ d′ b′ (both p q)) =
  both (compose {R = R} {R′} {S} (fixed h′ aa)
          (compose {R = R′} {S′} {S} p (fixed d (reverse bb))))
       (compose {R = S} {S′} {R} (fixed d′ bb)
          (compose {R = S′} {R′} {R} q (fixed h (reverse aa))))
  where
    aa = trans (reverse a) a′
    bb = trans (reverse b) b′

plan : ∀ {Γ T V} → Valid Γ → Formed Γ T → Formed Γ V → Plan (Match Γ T V)
plan g t v = ask (exposeRecord on g t) (λ { (declaration h a) →
  ask (exposeRecord on g v) (λ { (declaration d b) →
    require (compare g h d) (chosen h a d b) (λ p → prove (matched h a d b p)) }) right }) left

sameUniverse : ∀ {Γ T V i j} → Valid Γ → Γ ⊢ T ∶ U i → Γ ⊢ V ∶ U j → Match Γ T V → i ≡ j
sameUniverse g t v (matched h a d b (both p q)) =
  sameLevel g t (table′ h) a ∙ (levels g h d p q ∙ sym (sameLevel g v (table′ d) b))

annotate : ∀ {Γ S V ks i js xs} → Valid Γ → Formed Γ V → Row on Γ ks S i →
           In (env Γ) V S → Γ ⊢ Rec on js S xs ∶ S → Γ ⊢ Rec on js V xs ∶ V
annotate g (atLevel _ v) d b t with inputs d (raw equal) t
... | both c es = literal′ d (atDeclarationLevel g v (table′ d) b) b c es

-- Both operations construct a term with the requested annotation.
reannotate : ∀ {Γ T V js xs} → Valid Γ → Formed Γ V → Match Γ T V →
             Γ ⊢ Rec on js T xs ∶ T → Γ ⊢ Rec on js V xs ∶ V
reannotate g v (matched h a d b (both p q)) r =
  annotate g v d b (changeAnnotation h d p q (convert r (table′ h) a))

rebuildAt : ∀ {Γ T V r} → Valid Γ → Formed Γ V → Match Γ T V → Γ ⊢ r ∶ T →
            Σ (List Nat) (λ ks → Γ ⊢ rebuild ks V r ∶ V)
rebuildAt g v (matched h a d b (both _ q)) r =
  _ , annotate g v d b (copy h d q (convert r (table′ h) a))

module Example where
  open import RawConversion true using (none; miss)
  open import RecordChecking using (limited)
  open import RecordReplay using (outcome; accepted; rejected; pending)

  R = RCons on 1 (U 0) (RCons on 2 (U 1) (RNil on))
  S = RCons on 2 (U 1) (RCons on 1 (U 0) (RNil on))
  bad = RCons on 2 (U 0) (RCons on 1 (U 1) (RNil on))

  r : nil ⊢ R ∶ U 2
  r = table′ (column (miss (λ ()) none) (universe′ 0) (column none (universe′ 1) emptyRow))
  s : nil ⊢ S ∶ U 2
  s = table′ (column (miss (λ ()) none) (universe′ 1) (column none (universe′ 0) emptyRow))
  t : nil ⊢ bad ∶ U 2
  t = table′ (column (miss (λ ()) none) (universe′ 0) (column none (universe′ 1) emptyRow))

  alias : Formed nil (Let (U 2) R (var 0))
  alias = atLevel 2 (let′ (universe′ 2) r (variable′ hereD))

  computed : ∀ {T} → nil ⊢ T ∶ U 2 → Formed nil (App (Lam (U 2) (U 2) (var 0)) T)
  computed t = atLevel 2 (apply′ (lambda (universe′ 2) (universe′ 2) (variable′ hereP)) t)

  insufficient : outcome (run (limited 0) (plan nil✓ alias (computed s))) ≡ pending
  insufficient = refl
  both-exposed : outcome (run (limited 1) (plan nil✓ alias (computed s))) ≡ accepted
  both-exposed = refl
  wrong-fields : outcome (run (limited 1) (plan nil✓ alias (computed t))) ≡ rejected
  wrong-fields = refl

  -- Conversion is reflexive even when neither side exposes a record.
  Γ = param nil (U 2)
  same : In (env Γ) (var 0) (var 0)
  same = raw equal
  neutral : Formed Γ (var 0)
  neutral = atLevel 2 (variable′ hereP)
  no-record : outcome (run (limited 0) (plan (param✓ nil✓ (universe′ 2)) neutral neutral)) ≡ rejected
  no-record = refl
