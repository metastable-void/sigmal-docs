{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordIdentity where

open import Agda.Builtin.Bool using (Bool; true; false)
open import FunctionTerms
open import FunctionTyping using (nil; Valid; param; param✓; env; _⊢_∶_; product; lambda; variable′; hereP;
                                 apply′; convert; universe′; renameTyped; weakenP; unique; appEq; atLevel)
open import FunctionConversion using (U; Both; both; equal; Empty; variableHead)
open import LocalDefinitions using (In; localPiInjective; localPi; raw)
open import NeutralConversion using (module FreshFamily; lastArgument)
open FreshFamily using (atP; needed; enough; weaken; lower)
open import FunctionChecking using (Decide; yes; no; incomplete; module ReplayEvidence;
  module Conversion)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import FunctionNormalization using (absurd; module WithBudget; module WithNormalForms; outcome; Outcome)
open import KeyPayloadTyping using (slot; formed; points; key)
open import FiniteSums using (octet)
open import RecordFieldComparison using (done; invalid)
open import RecordKeyReplay using (fieldAt; Member; here; later)
open import ClosedSymbols using (Key)
import ResolvedKeyConversion as K
import FieldKeyContext as F

-- Use a fresh type family to test conversion for the fixed one-field shape.
module Pair {S : Set} (same : (x y : S) → Decide (x ≡ y)) {ks : List (Key S)}
            {a b : Key S} (i : Member a ks) (j : Member b ks) where
  open F.Fields same ks using (n; encode; agrees; module Names; module Keys)
  open K.Read n using (term)
  open K using (ctx; up)
  left = term (encode i)
  right = term (encode j)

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
  original = lambda (isType (encode i)) (renameTyped weakenP (isType (encode i))) (variable′ hereP)

  fromConversion : In (env (ctx n)) left right → Checks
  fromConversion e = convert original (product (isType (encode i))
    (renameTyped weakenP (isType (encode j)))) (localPi (raw equal) (enough e))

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

  decision = K.compare n (encode i) (encode j)

  verdict = Keys.answer decision

  matches : result ≡ done verdict
  matches with exact
  ... | both p _ = p ∙ cong done (sym (agrees i j))

  sound : result ≡ done true → In (env (ctx n)) left right
  sound p with decision | sym matches ∙ p
  ... | yes eq | _ = eq
  ... | no _ | ()

  complete : In (env (ctx n)) left right → result ≡ done true
  complete eq with decision | matches
  ... | yes _ | p = p
  ... | no miss | _ = absurd (miss eq)

  accepts : result ≡ done true → Checks
  accepts p = fromConversion (sound p)

  necessary : Checks → result ≡ done true
  necessary ok = complete (toConversion ok)

  rejects : result ≡ done false → Checks → Empty
  rejects bad ok with sym bad ∙ necessary ok
  ... | ()

module At {S : Set} (same : (x y : S) → Decide (x ≡ y)) (a b : Key S) =
  Pair same {a ∷ b ∷ []} here (later here)

-- Compare two nondependent arrows in one context of verified keys.
module Arrows {S : Set} (same : (x y : S) → Decide (x ≡ y)) {ks : List (Key S)}
              {a b x y : Key S} (p : Member a ks) (q : Member b ks)
              (s : Member x ks) (t : Member y ks) where
  module Domain = Pair same p s
  module Result = Pair same q t
  open Domain using (Δ; D; isType)
  open F.Fields same ks using (encode)

  source = Pi (D Domain.left) (atP Result.left)
  target = Pi (D Domain.right) (atP Result.right)
  formedTarget : Δ ⊢ target ∶ U 1
  formedTarget = product (isType (encode s)) (renameTyped weakenP (isType (encode t)))

  Matches = Both (Domain.result ≡ done true) (Result.result ≡ done true)
  sound : Matches → In (env Δ) source target
  sound (both d r) = localPi (appEq (raw equal) (weaken (Domain.sound d))) (enough (Result.sound r))

  complete : In (env Δ) source target → Matches
  complete eq with localPiInjective eq
  ... | both d r = both
    (Domain.complete (lower {a = Domain.left} {Domain.right} (lastArgument (variableHead 0) (variableHead 0) d)))
    (Result.complete (needed {e = Result.left} {Result.right} r))

-- The lambda names c. The package claims a → b. The caller wants x → y.
module Written {S : Set} (same : (x y : S) → Decide (x ≡ y)) (a b c x y : Key S) where
  keys = c ∷ a ∷ b ∷ x ∷ y ∷ []
  module Proof = Arrows same {keys} here here (later here) (later (later here))
  module Request = Arrows same {keys} (later here) (later (later here))
    (later (later (later here))) (later (later (later (later here))))
  open Proof.Domain using (Δ; body; original)
  Checks = Δ ⊢ body ∶ Proof.target
  proof = WithBudget.replay 0 Δ Proof.target body
  replay = outcome proof

  accepts : Proof.Matches → Checks
  accepts ok = convert original Proof.formedTarget (Proof.sound ok)

  necessary : Checks → Proof.Matches
  necessary ok = Proof.complete (unique original ok)

  supply : Checks → Request.Matches → Δ ⊢ body ∶ Request.target
  supply ok eq = convert ok Request.formedTarget (Request.sound eq)

  required : Checks → Δ ⊢ body ∶ Request.target → Request.Matches
  required ok other = Request.complete (unique ok other)

  -- Compare claims only after the original proof checks.
  open ReplayEvidence.Interface using (contextOK; resultType)
  client : Maybe Outcome
  client with proof
  ... | no _ = nothing
  ... | incomplete _ = nothing
  ... | yes p = just (outcome (Conversion.compare (WithNormalForms.conversion (WithBudget.service 0))
    (contextOK p) (resultType p) (atLevel 1 Request.formedTarget)))
