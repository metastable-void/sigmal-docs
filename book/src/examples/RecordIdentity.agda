{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordIdentity where

open import Agda.Builtin.Bool using (Bool; true; false)
open import FunctionTerms
open import FunctionTyping using (nil; Valid; param; param✓; env; _⊢_∶_; product; lambda; variable′; hereP;
                                 apply′; convert; universe′; renameTyped; weakenP; unique)
open import FunctionConversion using (U; Both; both; equal; Empty)
open import LocalDefinitions using (In; localPiInjective; localPi; raw)
open import NeutralConversion using (module FreshFamily)
open FreshFamily using (atP; needed; enough)
open import FunctionChecking using (Decide; yes; no)
open import FunctionNormalization using (absurd; module WithBudget; outcome)
open import KeyPayloadTyping using (slot; formed; points; key)
open import FiniteSums using (octet)
open import RecordFieldComparison using (done; invalid)
open import RecordKeyReplay using (fieldAt; here; later)
open import ClosedSymbols using (Key)
import ResolvedKeyConversion as K
import FieldKeyContext as F

-- Use a fresh type family to test conversion for the fixed one-field shape.
module At {S : Set} (same : (x y : S) → Decide (x ≡ y)) (a b : Key S) where
  open F.Fields same (a ∷ b ∷ []) using (n; encode; agrees; module Names; module Keys)
  open K.Read n using (term)
  open K using (ctx; up)
  left = term (encode here)
  right = term (encode (later here))

  keyType : ∀ m → ctx m ⊢ up m key ∶ U 0
  keyType zero = apply′ (apply′ (apply′ (slot 16 refl)
                   (apply′ (slot 3 refl) (formed points)))
                   (apply′ (slot 3 refl) (formed octet))) (slot 0 refl)
  keyType (suc m) = renameTyped weakenP (keyType m)

  Δ = param (ctx n) (Pi (up n key) (U 1))

  valid : Valid Δ
  valid = param✓ (K.valid n) (product (keyType n) (universe′ 1))

  D : Term → Term
  D k = App (var 0) (ren suc k)

  isType : ∀ k → Δ ⊢ D (term k) ∶ U 1
  isType k = apply′ (variable′ hereP) (renameTyped weakenP (K.typed n k))

  -- At the second binder, atP k is D applied to k under the function argument.
  body = Lam (D left) (atP left) (var 0)
  claim = Pi (D left) (atP right)
  Checks = Δ ⊢ body ∶ claim

  replay = outcome (WithBudget.replay 0 Δ claim body)

  original : Δ ⊢ body ∶ Pi (D left) (atP left)
  original = lambda (isType (encode here)) (renameTyped weakenP (isType (encode here))) (variable′ hereP)

  fromConversion : In (env (ctx n)) left right → Checks
  fromConversion e = convert original (product (isType (encode here))
    (renameTyped weakenP (isType (encode (later here))))) (localPi (raw equal) (enough e))

  toConversion : Checks → In (env (ctx n)) left right
  toConversion ok with localPiInjective (unique original ok)
  ... | both _ result = needed {e = left} {right} result

  row : Key S → List (RecordKeyReplay.Entry (Key S))
  row k = fieldAt k (U 0) ∷ []

  result = Names.compareCheckedKeys 0 nil (row a) (row b)

  -- Check both names in one declaration too. Only equal keys give a duplicate.
  fields = fieldAt a (U 0) ∷ row b
  combined = Names.compareCheckedKeys 0 nil fields fields

  together : Bool → RecordFieldComparison.Attempt Bool
  together true = invalid
  together false = done true

  Matches : Bool → Set
  Matches answer = Both (result ≡ done answer) (combined ≡ together answer)

  exact : Matches (Keys.answer (Keys.equal a b))
  exact with Keys.equal a a | Keys.equal b a | Keys.equal a b
  ... | no miss | _ | _ = absurd (miss refl)
  ... | yes _ | yes _ | yes _ = both refl refl
  ... | yes _ | no miss | yes p = absurd (miss (sym p))
  ... | yes _ | yes p | no miss = absurd (miss (sym p))
  ... | yes _ | no _ | no _ with Keys.equal b b
  ...   | no miss = absurd (miss refl)
  ...   | yes _ = both refl refl

  decision = K.compare n (encode here) (encode (later here))

  verdict = Keys.answer decision

  matches : result ≡ done verdict
  matches with exact
  ... | both p _ = p ∙ cong done (sym (agrees here (later here)))

  accepts : result ≡ done true → Checks
  accepts p with decision | sym matches ∙ p
  ... | yes eq | _ = fromConversion eq
  ... | no _ | ()

  necessary : Checks → result ≡ done true
  necessary ok with decision | matches
  ... | yes _ | p = p
  ... | no miss | _ = absurd (miss (toConversion ok))

  rejects : result ≡ done false → Checks → Empty
  rejects bad ok with sym bad ∙ necessary ok
  ... | ()
