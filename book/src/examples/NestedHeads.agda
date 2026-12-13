{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module NestedHeads where

open import Agda.Builtin.Bool using (true)
open import RawTerms true
open import Agda.Builtin.Maybe using (just)
open import Agda.Builtin.Sigma using (_,_)
open import RawConversion true using (U; Steps; stop; _then_)
open import RawDefinitions true using (expand)
open import RawTyping true using (Context; env)
open import RecordHeads using (Kind; sort; arrow; recordType; tag; shape; fixed; untouched;
  StableHead; module Search)
open import DeclarationCode using (Code; plain; index; record′; blank; add)
open import CheckedCodes using (module Encoding)
open import NestedConversion using (Meets; join; universeLevels)
open import NestedTransport using (advance)
open import NestedApplications using (In; reverse)
open import NestedTyping
open import NestedExpansion using (formedResult; resultEq)
import NestedFields as F
open Encoding In using (expandedRow)

tagged : ∀ {t a} → Code t a → shape t ≡ shape a
tagged index = refl
tagged (plain _ _) = refl
tagged (record′ blank) = refl
tagged (record′ (add _ _ _)) = refl

advanceAll : ∀ {t u v} → Steps t u → Meets t v → Meets u v
advanceAll stop h = h
advanceAll (p then ps) h = advanceAll ps (advance p h)

forced : ∀ {y x f xs k} → Steps y x → StableHead x →
         tag f ≡ just k → Meets y (node f xs) → shape x ≡ just k
forced a n h eq with advanceAll a eq
... | join l c p d r = sym (n l) ∙ (tagged c ∙ (untouched p ∙ (sym (tagged d) ∙ fixed h r)))

-- The annotation and the exposed row have the same level because
-- the checker obtained this row by reduction of the annotation.
data Exposes (Γ : Context) (T : Term) : Kind → Set where
  level : ∀ i → In (env Γ) T (U i) → Exposes Γ T sort
  function : ∀ A B → Formed Γ (Pi A B) → In (env Γ) T (Pi A B) → Exposes Γ T arrow
  declaration : ∀ {ks R i} → Row on Γ ks R i → Γ ⊢ T ∶ U i → In (env Γ) T R → Exposes Γ T recordType

required : ∀ {Γ T x k} → Steps (sub (expand (env Γ)) T) x → StableHead x →
           Exposes Γ T k → shape x ≡ just k
required a n (level _ eq) = forced a n refl eq
required a n (function _ _ _ eq) = forced a n refl eq
required a n (declaration emptyRow _ eq) = forced a n refl eq
required a n (declaration (column _ _ _) _ eq) = forced a n refl eq

recover : ∀ {Γ T x A k i} → Valid Γ → Γ ⊢ T ∶ U i → Γ ⊢ x ∶ U i → Γ ⊢ x ∶ A →
          In (env Γ) T x → shape x ≡ just k → Exposes Γ T k
recover g t a (convert p _ _) eq h = recover g t a p eq h
recover g t a (universe′ i) eq refl = level i eq
recover g t a p@(product _ _) eq refl = function _ _ (atLevel _ p) eq
recover g t a p@(table′ {on} emptyRow) eq refl with universeLevels (unique g a p)
... | refl = declaration emptyRow t eq
recover g t a p@(table′ {on} h@(column _ _ _)) eq refl with universeLevels (unique g a p)
... | refl = declaration h t eq

supplyHead : ∀ {Γ T x k} → Valid Γ → Formed Γ T → Steps (sub (expand (env Γ)) T) x →
             shape x ≡ just k → Exposes Γ T k
supplyHead g (atLevel _ a) ps h =
  let t = formedResult g a ps in recover g a t t (resultEq g a ps) h

-- A projection can have used an arbitrary convertible row. Get a
-- reduction of the inferred type to a row before attaching a level.
asRow : ∀ {Γ T R ks i} → Valid Γ → Formed Γ T → Row on Γ ks R i → In (env Γ) T R →
        Exposes Γ T recordType
asRow g (atLevel _ a) h eq with expandedRow g h
... | _ , d with F.exposes d (reverse eq)
...   | F.found ps blank = supplyHead g (atLevel _ a) ps refl
...   | F.found ps (add _ _ _) = supplyHead g (atLevel _ a) ps refl

open Search Exposes required supplyHead public
