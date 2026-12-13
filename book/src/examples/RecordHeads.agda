{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordHeads where

open import Agda.Builtin.Bool using (true)
open import RawTerms true
open import RawConversion true hiding (product)
open import RawDefinitions true
open import RawTyping true
open import RawPreservation true using (preserveSteps)
open import RawEquality true using (module Answers; Decide; Judgment; yes; no; incomplete)
open import RecordConversion using (still; Result; answer; exhausted; run; extend; Limit; unfinished)
open import Agda.Builtin.Nat using (_+_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import RawExchange true using
  (Permutes; leaf; node′; exchange; meet-up-to-order; via; follows; backwards; reduces)
open Assigns

-- Expansion keeps each binder position. The new assumption still uses its
-- written type, which converts to the expansion of that type.
assignment : ∀ {Γ} → Valid Γ → Assigns Γ Γ (expand (env Γ))
typed (assignment nil✓) ()
typed (assignment (param✓ {Γ} {A} g a)) hereP
  rewrite expandShift (expand (env Γ)) (expand (assume (env Γ))) (λ i → refl) A =
    convert (variable′ hereP) (renameTyped weakenP (substitute (assignment g) a))
      (renameIn suc (λ p → unfold (pastVar p)) (termExpansion (env Γ) A))
typed (assignment (param✓ {Γ} g a)) (skipP {B = B} p)
  rewrite expandShift (expand (env Γ)) (expand (assume (env Γ))) (λ i → refl) B =
    renameTyped weakenP (typed (assignment g) p)
typed (assignment (local✓ {Γ} {A} {v} g a x)) hereD
  rewrite expandShift (expand (env Γ)) (expand (define (env Γ) v)) (λ i → refl) A =
    renameTyped weakenD (substitute (assignment g) x)
typed (assignment (local✓ {Γ} {v = v} g a x)) (skipD {B = B} p)
  rewrite expandShift (expand (env Γ)) (expand (define (env Γ) v)) (λ i → refl) B =
    renameTyped weakenD (typed (assignment g) p)
equations (assignment _) p = raw (equality (unfolds p))

formedResult : ∀ {Γ T i x} → Valid Γ → Γ ⊢ T ∶ U i → Steps (sub (expand (env Γ)) T) x →
               Γ ⊢ x ∶ U i
formedResult g a ps = preserveSteps g (substitute (assignment g) a) ps

data Kind : Set where sort arrow recordType : Kind

tag : Form → Maybe Kind
tag (universe _) = just sort
tag pi = just arrow
tag (rowEnd _) = just recordType
tag (rowField _ _) = just recordType
tag _ = nothing

shape : Term → Maybe Kind
shape (var _) = nothing
shape (node f _) = tag f

-- The outer form of a universe, product or declaration cannot contract.
fixed : ∀ {k x y} → shape x ≡ just k → Steps x y → shape y ≡ just k
fixed h stop = h
fixed h (keep _ then ps) = fixed h ps

untouched : ∀ {x y} → Permutes x y → shape x ≡ shape y
untouched stop = refl
untouched (leaf then ps) = untouched ps
untouched (node′ _ then ps) = untouched ps
untouched (exchange _ _ _ then ps) = untouched ps

-- It suffices to know that no further reduction can change the outer form.
StableHead : Term → Set
StableHead x = ∀ {y} → Steps x y → shape y ≡ shape x

visible : ∀ x → Maybe (StableHead x)
visible x with shape x in p
... | nothing = nothing
... | just k = just (λ ps → fixed p ps)

forced : ∀ {E T x f xs k} → Steps (sub (expand E) T) x → StableHead x →
         tag f ≡ just k → In E T (node f xs) → shape x ≡ just k
forced a n h eq with meet-up-to-order (follows (backwards (reduces (fromSteps a))) (fullExpansion eq))
... | via l p r = sym (n l) ∙ (untouched p ∙ fixed h r)

data Exposes (Γ : Context) (T : Term) : Kind → Set where
  level : ∀ i → In (env Γ) T (U i) → Exposes Γ T sort
  function : ∀ A B → Formed Γ (Pi A B) → In (env Γ) T (Pi A B) → Exposes Γ T arrow
  declaration : ∀ {ks R i} → Row on Γ ks R i → In (env Γ) T R → Exposes Γ T recordType

required : ∀ {Γ T x k} → Steps (sub (expand (env Γ)) T) x → StableHead x →
           Exposes Γ T k → shape x ≡ just k
required a n (level _ eq) = forced a n refl eq
required a n (function _ _ _ eq) = forced a n refl eq
required a n (declaration emptyRow eq) = forced a n refl eq
required a n (declaration (column _ _ _) eq) = forced a n refl eq

recover : ∀ {Γ T x A k} → Γ ⊢ x ∶ A → In (env Γ) T x → shape x ≡ just k → Exposes Γ T k
recover (convert p _ _) eq h = recover p eq h
recover (universe′ i) eq refl = level i eq
recover p@(product _ _) eq refl = function _ _ (atLevel _ p) eq
recover (table′ {on} emptyRow) eq refl = declaration emptyRow eq
recover (table′ {on} h@(column _ _ _)) eq refl = declaration h eq

matches : ∀ h (k : Kind) → Decide (h ≡ just k)
matches nothing _ = no (λ ())
matches (just sort) sort = yes refl
matches (just arrow) arrow = yes refl
matches (just recordType) recordType = yes refl
matches (just sort) arrow = no (λ ())
matches (just sort) recordType = no (λ ())
matches (just arrow) sort = no (λ ())
matches (just arrow) recordType = no (λ ())
matches (just recordType) sort = no (λ ())
matches (just recordType) arrow = no (λ ())

-- Search stops as soon as the head is fixed. The conversion proof
-- supplies both directions of the test for that head.
module Search {Rel} (P : Context → Term → Kind → Set)
  (need : ∀ {Γ T x k} → Steps (sub (expand (env Γ)) T) x → StableHead x →
          P Γ T k → shape x ≡ just k)
  (give : ∀ {Γ T x k} → Judgments.Valid Rel Γ → Judgments.Formed Rel Γ T →
          Steps (sub (expand (env Γ)) T) x → shape x ≡ just k → P Γ T k) where
  open Judgments Rel renaming (Valid to Good; Formed to Type) using ()
  open Answers

  classify : ∀ {Γ T x} → Good Γ → Type Γ T → ∀ k → Steps (sub (expand (env Γ)) T) x →
             StableHead x → Judgment Limit (P Γ T k)
  classify {Γ} {T} {x} g a k ps n with matches (shape x) k
  ... | no f = no (λ h → f (need ps n h))
  ... | yes h = yes (give g a ps h)

  inspect : ∀ {Γ T} → Good Γ → Type Γ T → ∀ k → Result (sub (expand (env Γ)) T) →
            Judgment Limit (P Γ T k)
  inspect g a k exhausted = incomplete unfinished
  inspect g a k (answer x ps n) =
    classify g a k ps (λ r → cong shape (still n (ordinarySteps r)))

  expose : Nat → ∀ {Γ T} → Good Γ → Type Γ T → ∀ k → Judgment Limit (P Γ T k)
  expose fuel {Γ} {T} g a k with visible (sub (expand (env Γ)) T)
  ... | just n = classify g a k stop n
  ... | nothing = inspect g a k (run fuel _)

  stable : ∀ fuel extra {Γ T} (g : Good Γ) (a : Type Γ T) k →
           (expose fuel g a k ≡ incomplete unfinished → Empty) →
           expose (fuel + extra) g a k ≡ expose fuel g a k
  stable fuel extra {Γ} {T} g a k ok with visible (sub (expand (env Γ)) T)
  ... | just n = refl
  ... | nothing = cong (inspect g a k)
    (extend fuel extra _ (λ p → ok (cong (inspect g a k) p)))

  classified : ∀ {Γ T x} (g : Good Γ) (a : Type Γ T) k
               (p : Steps (sub (expand (env Γ)) T) x) (n : StableHead x) → Settled (classify g a k p n)
  classified {x = x} g a k p n with matches (shape x) k
  ... | yes _ = proved
  ... | no _ = refuted

  inspected : ∀ b {Γ T} (g : Good Γ) (a : Type Γ T) k →
              (run b (sub (expand (env Γ)) T) ≡ exhausted → Empty) → Settled (expose b g a k)
  inspected b {Γ} {T} g a k ready with visible (sub (expand (env Γ)) T)
  ... | just n = classified g a k stop n
  ... | nothing with run b (sub (expand (env Γ)) T) | ready
  ...   | exhausted | f with f refl
  ...     | ()
  inspected b g a k ready | nothing | answer x p n | _ =
    classified g a k p (λ r → cong shape (still n (ordinarySteps r)))

supplyHead : ∀ {Γ T x k} → Valid Γ → Formed Γ T → Steps (sub (expand (env Γ)) T) x →
             shape x ≡ just k → Exposes Γ T k
supplyHead {Γ} {T} g (atLevel _ a) ps h = recover (formedResult g a ps)
  (trans (termExpansion (env Γ) T) (raw (fromSteps ps))) h

open Search Exposes required supplyHead public

module Example where
  -- A : U 0, T = { item : A }, r : T. Expansion must retain the outer A.
  base = param nil (U 0)
  original = RCons on 7 (var 0) (RNil on)
  Γ = param (local base (U 0) original) (var 0)
  valid : Valid Γ
  valid = param✓ (local✓ (param✓ nil✓ (universe′ 0)) (universe′ 0)
    (table′ (column none (variable′ hereP) emptyRow))) (variable′ hereD)

  alias : Formed Γ (var 1)
  alias = atLevel 0 (variable′ (skipP hereD))

  expanded = RCons on 7 (var 2) (RNil on)
  expanded-type : Γ ⊢ var 0 ∶ expanded
  expanded-type = substitute (assignment valid) (variable′ hereP)

  projected : Γ ⊢ Get on 7 (var 0) ∶ var 2
  projected = get′ (column none (variable′ (skipP (skipD hereP))) emptyRow) expanded-type head

  open import RecordConversion using ()
  open RecordConversion.Example using (result; differs; pending)
    renaming (matches to found)

  record-alias : result (expose 0 valid alias recordType) ≡ found
  record-alias = refl

  wrong-head : result (expose 0 valid alias arrow) ≡ differs
  wrong-head = refl

  unknown : Formed Γ (var 2)
  unknown = atLevel 0 (variable′ (skipP (skipD hereP)))
  rigid : result (expose 0 valid unknown recordType) ≡ differs
  rigid = refl

  universe-test : result (expose 0 valid (atLevel 1 (universe′ 0)) sort) ≡ found
  universe-test = refl

  identity-type : Formed Γ (Pi (var 2) (var 3))
  identity-type = atLevel 0 (product (Formed.formation unknown)
    (renameTyped weakenP (Formed.formation unknown)))

  function-test : result (expose 0 valid identity-type arrow) ≡ found
  function-test = refl

  delayed : Formed Γ (Let (U 0) (var 1) (var 0))
  delayed = atLevel 0 (let′ (universe′ 0) (variable′ (skipP hereD)) (variable′ hereD))
  needs-step : result (expose 0 valid delayed recordType) ≡ pending
  needs-step = refl
  exposed : result (expose 1 valid delayed recordType) ≡ found
  exposed = refl

  visible-row : Formed Γ (RCons on 8 (Let (U 0) (var 1) (var 0)) (RNil on))
  visible-row = atLevel 0 (table′ (column none (Formed.formation delayed) emptyRow))
  skips-field : result (expose 0 valid visible-row recordType) ≡ found
  skips-field = refl
  excludes-product : result (expose 0 valid visible-row arrow) ≡ differs
  excludes-product = refl
