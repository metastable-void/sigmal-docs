{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module TextList where

open import Agda.Builtin.Maybe using (just)
open import Agda.Builtin.Sigma using (fst; snd)
open import FunctionTerms
open import FunctionTyping using (Context; param; Valid; param✓; _⊢_∶_; Assigns; assignParam;
  variable′; hereP; skipP; apply′; substitute)
open import FunctionConversion using (U)
open import FunctionChecking using (module ReplayEvidence)
open import ByteArguments using (raise; before)
open import ResolvedKeyConversion using (up; siteHead; module Read)
open import KeyPayloads using (instanceAt; point; seq; nil)
open import KeyPayloadTyping as K using (slot; formed; points; key; textHead)
open import ClosedSymbols using (text)
open import ScalarInstall using (_⇒_)
open import ScalarTyping using (weaken)
open import ScalarApplication using (module UnicodeScalar)
open import ScalarPayload using (module Public)
import ByteListTyping as T
import ByteListInputs as L
import SequenceKeys as S
import InterfaceSubstitution as I
import FiniteSums as D

-- The key declarations precede the fourteen inputs of the tree builder,
-- Holds, Yes, Scalar, Make and the scalar eliminator.
module Use (Ω : Context) (g : Valid Ω) (prefix : before 19 Ω ≡ just K.Γ)
           (A encode : Term) (a : Ω ⊢ A ∶ U 0) (e : Ω ⊢ encode ∶ A ⇒ up 19 point) where
  Γ = param Ω (var 19)
  old : ∀ {t X} → K.Γ ⊢ t ∶ X → Γ ⊢ up 20 t ∶ up 20 X
  old = raise 20 Γ prefix

  brand = App (up 20 (instanceAt 12)) (var 0)
  values = up 20 (instanceAt 15) ∷ up 20 (App (var 1) point) ∷ up 20 (nil point) ∷
           up 20 (seq point) ∷ ren suc encode ∷ up 20 point ∷ ren suc A ∷ brand ∷ up 20 key ∷ []

  inputs : Assigns S.inputs Γ (I.images values)
  inputs =
    let p = formed points
        q = apply′ (slot 3 refl) p
        sym = apply′ (apply′ (apply′ (slot 16 refl) q) (apply′ (slot 3 refl) (formed D.octet))) (slot 0 refl)
    in assignParam (assignParam (assignParam (assignParam (assignParam (assignParam
        (assignParam (assignParam (assignParam I.emptyAssignment (old sym))
        (apply′ (old (siteHead 0)) (variable′ hereP))) (weaken a))
        (old p)) (weaken e)) (old q))
        (old (apply′ (slot 2 refl) p))) (old (apply′ (slot 1 refl) p))) (old textHead)

  module ListAdapter = T.Use (fst T.declarations) (snd T.declarations) Γ (I.images values) inputs
  open ListAdapter using (dst; loaded) renaming (σ₄ to σ) public
  valid : Valid dst
  valid = ListAdapter.extend (ReplayEvidence.Interface.contextOK (snd T.declarations))
          (param✓ g (raise 19 Ω prefix (slot 0 refl)))

  list = sub σ L.list
  adapter = sub σ S.adapter
  typed : dst ⊢ adapter ∶ list ⇒ up 24 key
  typed = ListAdapter.typed

  empty : dst ⊢ sub σ L.empty ∶ list
  empty = substitute loaded L.nilProof
  prepend : dst ⊢ sub σ L.put ∶ Pi (up 5 A) (Pi (up 1 list) (up 2 list))
  prepend = substitute loaded L.consProof

  reader : ∀ xs → dst ⊢ Read.term 24 (text xs) ∶ up 24 key
  reader xs = raise 24 dst {K.Γ} prefix (K.textKey (K.Literals.textTrees xs))

module Checked = Use UnicodeScalar.I.client UnicodeScalar.valid refl UnicodeScalar.I.S
  Public.encode (variable′ (skipP (skipP hereP))) Public.typed
