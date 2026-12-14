{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module PreludeLists where

open import Agda.Builtin.Maybe using (just)
open import Agda.Builtin.Sigma using (fst; snd; Σ; _,_)
open import Agda.Builtin.Nat using (_+_)
open import FunctionTerms
open import FunctionTyping using (Renames; renameTyped; Valid; _⊢_∶_; Context; env; unique; local)
open import FunctionChecking using (module ReplayEvidence)
open import FunctionConversion using (variableHead; Empty; U; _≈_)
open import LocalDefinitions using (In; expanded; unfold; newest)
open import NeutralConversion using (lastArgument; decompose)
open import KeyPayloadConversion using () renaming (one to unary; two to binary)
open import KeyPayloads using (instanceAt)
open import ResolvedKeyConversion using (up; ctx)
open import FamilyBranches using (one)
open import ScalarApplication using (module UnicodeScalar)
open import PreludeLink as L using (include; module Append)
open import ByteArguments as A using (before)
import ScalarInstall as N
import KeyPayloadTyping as K
import OctetKeys as O
import SequenceKeys as S
import TextList as T
import ByteListTyping as B
import ByteListInputs as I

-- Scalar uses the existing Nat eliminator. Fin and CString stay in scope.
module Text = Append (include 21 L.target {N.Γ} refl)
scalars = Text.target 5 UnicodeScalar.I.client
scalarOK : Valid scalars
scalarOK = Text.valid 5 UnicodeScalar.I.client refl L.valid UnicodeScalar.valid

-- Include the Fin declarations under the five CString and five Scalar entries.
chain : ∀ {Γ Δ Ω ρ θ} → Renames Γ Δ ρ → Renames Δ Ω θ → Renames Γ Ω (λ i → θ (ρ i))
Renames.position (chain {ρ = ρ} {θ} r s) {A = A} p
  rewrite sym (renRen θ ρ (λ i → θ (ρ i)) (λ _ → refl) A) = Renames.position s (Renames.position r p)
Renames.body (chain {ρ = ρ} {θ} r s) {v = v} p
  rewrite sym (renRen θ ρ (λ i → θ (ρ i)) (λ _ → refl) v) = Renames.body s (Renames.body r p)

octets : Renames O.client scalars (λ i → 10 + L.Join.move 7 i)
octets = chain (L.Join.preserves 7 O.client refl) (include 10 scalars refl)

-- A variable for Scalar and the application Fin brand n have different heads.
disjoint : ∀ {i j b n} → var i ≈ App (App (var j) b) n → Empty
disjoint {i} {j} e with decompose (variableHead i) (binary j) e
... | ()

consType : Term → Term → Term
consType A xs = Pi A (Pi (up 1 xs) (up 2 xs))

moveCons : ∀ {Γ Δ ρ t} A xs → Renames Γ Δ ρ → Γ ⊢ t ∶ consType A xs →
  Δ ⊢ ren ρ t ∶ consType (ren ρ A) (ren ρ xs)
moveCons {ρ = ρ} A xs r p with renameTyped r p
... | q rewrite renWeaken (liftR inner ρ) (ren suc xs) | renWeaken ρ xs = q

module Byte = Append octets

-- Keep the bound symbolic through the proof and instantiate it once below.
module At (n : Nat) where
  module Payload = I.At n
  module Instance = Payload.A
  byteValid = Instance.extend (ReplayEvidence.Interface.contextOK (snd B.declarations)) B.initial
  bytes = Byte.target 5 Instance.dst
  bytesOK : Valid bytes
  bytesOK = Byte.valid 5 Instance.dst refl scalarOK byteValid

  -- The list site, List, Nil and Cons agree. Each adapter keeps its own eliminator.
  withoutFold : Σ Context λ Γ → before 1 T.Checked.dst ≡ just Γ
  withoutFold = _ , refl

  common : before 1 bytes ≡ just (Text.target 9 (fst withoutFold))
  common = refl

  toBytes : Renames (fst withoutFold) bytes (λ i → suc (Text.move 9 i))
  toBytes = one (Text.preserves 9 (fst withoutFold) refl)

  module Last = Append toBytes
  both = Last.target 1 T.Checked.dst
  valid : Valid both
  valid = Last.valid 1 T.Checked.dst (snd withoutFold) bytesOK T.Checked.valid

  fromText = Last.move 1
  fromBytes : Ren
  fromBytes i = suc (Byte.move 5 i)

  useText : Renames T.Checked.dst both fromText
  useText = Last.preserves 1 T.Checked.dst (snd withoutFold)
  useBytes : Renames Instance.dst both fromBytes
  useBytes = one (Byte.preserves 5 Instance.dst refl)

  -- The two eliminators come first, followed by Cons, Nil, List and its site.
  key = ren (λ i → 46 + i) K.key
  brand = App (ren (λ i → 46 + i) (instanceAt 12)) (var 5)
  list = App (var 4) brand
  nil = App (var 3) brand
  scalar = var 8
  index = ren fromBytes (up 5 (A.fin n))
  seq : Term → Term
  seq A = App list A
  empty : Term → Term
  empty A = App nil A

  symAlias : In (env both) (var 41) key
  symAlias = unfold (Renames.body (include 41 both {local (ctx 4) (U 0) (up 4 K.key)} refl) newest)

  textNil : both ⊢ empty scalar ∶ seq scalar
  textNil = renameTyped useText T.Checked.empty
  byteNil : both ⊢ empty index ∶ seq index
  byteNil = renameTyped useBytes Payload.emptyList

  textCons : both ⊢ App (App (var 2) brand) scalar ∶ consType scalar (seq scalar)
  textCons = renameTyped useText T.Checked.prepend
  byteCons : both ⊢ App (App (var 2) brand) index ∶ consType index (seq index)
  byteCons = moveCons (up 5 (A.fin n)) (sub Instance.σ₄ I.list) useBytes Payload.nonempty

  textKey : both ⊢ ren fromText T.Checked.adapter ∶ Pi (seq scalar) (ren suc key)
  textKey = renameTyped useText T.Checked.typed
  byteKey : both ⊢ ren fromBytes (sub Instance.σ₄ S.adapter) ∶ Pi (seq index) (ren suc key)
  byteKey = renameTyped useBytes Instance.typed

  different : In (env both) (seq scalar) (seq index) → Empty
  different e = disjoint (expanded (lastArgument (unary 4) (unary 4) e))

  cannotSwap : both ⊢ empty scalar ∶ seq index → Empty
  cannotSwap p = different (unique {Γ = both} {t = empty scalar} {A = seq scalar} {B = seq index} textNil p)

module Standard = At 256
