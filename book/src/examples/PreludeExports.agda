{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module PreludeExports where

open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (_+_)
open import Agda.Builtin.Bool using (true)
open import RawTerms true
open import RawTyping true
open import RawConversion true using (U; _⇒_; projectβ; stayFields; Select; pick; subStep; stay; step)
open import RecordConversion using (select)
open import RawEquality true using (yes)
open import RawDefinitions true using (unfold; pastVar; pastDef; renameIn; dropRaised; reverse; raw)
open import TargetEmbedding using (embed)
open import ResolvedKeyConversion using (up)
open import RecordReplay using (replay; accepted; rejected; outcome)
open import RecordChecking using (module Run)
open import RawChecking true using (module ReplayEvidence)
open ReplayEvidence.Interface using (resultTerm)
import StringKeyAdapter as Adapter
import PreludeReplay as API
open import FunctionConversion using (Empty)
import FunctionTyping as FT
import FunctionTerms as F
import FunctionEmbedding as E
import PreludeDeclarations as P
import PreludeLink as L
import PreludeStrings as C
import PreludeWrappers as W
import PreludeLists as Lists

-- Check the original field list as a record before replacing any inputs.
module R where
  open import RecordFieldComparison using (labelled) renaming (Field to Entry)

  schema : List Entry → Term
  schema [] = RNil on
  schema (labelled k A ∷ xs) = RCons on k (embed A) (schema xs)

  labels : List Entry → List Nat
  labels [] = []
  labels (labelled k _ ∷ xs) = k ∷ labels xs

  values : ∀ xs → Fields (slots (labels xs))
  values [] = end
  values (labelled k v ∷ xs) = embed v ▹ values xs

  row = schema API.schema
  recordValue = Rec on (labels P.official) row (values P.official)
  Γ = E.context (P.inputs L.numbers)

  checked : ∀ Γ A t → replay 6 Γ A t ≡ accepted → Γ ⊢ t ∶ A
  checked Γ A t ok = resultTerm (Adapter.Link.evidence (Run.replay 6 Γ A t) ok)

  typed : Γ ⊢ recordValue ∶ row
  typed = checked Γ row recordValue refl

module Client where
  -- Type a client using only the prelude signature.
  Γ = param nil R.row
  module Read (k j : Nat) where
    carrier = Get on k (var 0)
    fn = Get on j (var 0)
    T = Pi carrier (Get on 6 (var 1))
    checkA = Run.replay 6 Γ (U 0) carrier
    checkFn = Run.replay 6 Γ T fn

  module T = Read 7 10
  module B = Read 8 12

  wrong : replay 6 Γ T.T B.fn ≡ rejected
  wrong = refl

  module Use {Δ : Context} {p : Term} (checked : Δ ⊢ p ∶ R.row) where
    m : Assigns Γ Δ (single p)
    m = assignParam Adapter.Link.vacant checked

    textType : Δ ⊢ Get on 7 p ∶ U 0
    textType = substitute m (resultTerm (Adapter.Link.evidence T.checkA refl))
    byteType : Δ ⊢ Get on 8 p ∶ U 0
    byteType = substitute m (resultTerm (Adapter.Link.evidence B.checkA refl))
    key = Get on 6 p
    textFn : Δ ⊢ Get on 10 p ∶ Pi (Get on 7 p) (ren suc key)
    textFn = substitute m (resultTerm (Adapter.Link.evidence T.checkFn refl))
    byteFn : Δ ⊢ Get on 12 p ∶ Pi (Get on 8 p) (ren suc key)
    byteFn = substitute m (resultTerm (Adapter.Link.evidence B.checkFn refl))

    call : ∀ {f A x} → Δ ⊢ f ∶ Pi A (ren suc key) → Δ ⊢ x ∶ A → Δ ⊢ App f x ∶ key
    call {x = x} h a with apply′ h a
    ... | b rewrite dropRaised x key = b

    text : ∀ {A x} → Get on 7 p ⇒ A → Δ ⊢ x ∶ A → Δ ⊢ App (Get on 10 p) x ∶ key
    text e x = call textFn (convert x textType (reverse (raw (step e))))
    bytes : ∀ {A x} → Get on 8 p ⇒ A → Δ ⊢ x ∶ A → Δ ⊢ App (Get on 12 p) x ∶ key
    bytes e x = call byteFn (convert x byteType (reverse (raw (step e))))

-- Weaken through later declarations, keeping all existing definition bodies.
before : Nat → Context → Maybe Context
before zero Γ = just Γ
before (suc n) (param Γ A) = before n Γ
before (suc n) (local Γ A v) = before n Γ
before (suc n) nil = nothing

shift : Nat → Sub
shift n i = var (n + i)

earlier : ∀ k Γ {Δ} → before k Γ ≡ just Δ → Assigns Δ Γ (shift k)
Assigns.typed (earlier zero Γ refl) {A = A} p rewrite subId var (λ _ → refl) A = variable′ p
Assigns.equations (earlier zero Γ refl) {v = v} p rewrite subId var (λ _ → refl) v = unfold p
Assigns.typed (earlier (suc k) (param Γ A) eq) {A = B} p
  rewrite sym (renSub suc (shift k) (shift (suc k)) (λ _ → refl) B) =
  renameTyped weakenP (Assigns.typed (earlier k Γ eq) p)
Assigns.equations (earlier (suc k) (param Γ A) eq) {v = v} p
  rewrite sym (renSub suc (shift k) (shift (suc k)) (λ _ → refl) v) =
  renameIn suc (λ q → unfold (pastVar q)) (Assigns.equations (earlier k Γ eq) p)

Assigns.typed (earlier (suc k) (local Γ A v) eq) {A = B} p
  rewrite sym (renSub suc (shift k) (shift (suc k)) (λ _ → refl) B) =
  renameTyped weakenD (Assigns.typed (earlier k Γ eq) p)
Assigns.equations (earlier (suc k) (local Γ A v) eq) {v = w} p
  rewrite sym (renSub suc (shift k) (shift (suc k)) (λ _ → refl) w) =
  renameIn suc (λ q → unfold (pastDef q)) (Assigns.equations (earlier k Γ eq) p)

-- The numeric context gained twelve declarations for CString, eleven for
-- the two lists, two site parameters and four entries for the wrappers.
module Fill (Δ : Context)
    (included : before 17 Δ ≡ just (E.context L.target))
    (numeric : before 29 Δ ≡ just (E.context L.numbers))
    (A B f g : Term) (a : Δ ⊢ A ∶ U 0) (b : Δ ⊢ B ∶ U 0)
    (p : Δ ⊢ f ∶ Pi A (var 48)) (q : Δ ⊢ g ∶ Pi B (var 48)) where
  CStr = sub (shift 17) (embed L.carrier)
  c : Δ ⊢ CStr ∶ U 0
  c = substitute (earlier 17 Δ included) (E.typed {Γ = L.target} L.formed)
  σ = consSub g (consSub f (consSub CStr (consSub B (consSub A (shift 29)))))
  inputs : Assigns R.Γ Δ σ
  inputs = assignParam (assignParam (assignParam (assignParam (assignParam (earlier 29 Δ numeric) a) b) c) p) q

  prelude = sub σ R.recordValue
  valid : Δ ⊢ prelude ∶ R.row
  valid = substitute inputs R.typed

  readField : ∀ k {s : Select k (R.labels P.official)} → select k (R.labels P.official) ≡ yes s →
    Get on k prelude ⇒ sub σ (pick s (R.values P.official))
  readField k {s} _ =
    subStep {t = Get on k R.recordValue} σ σ (λ i → stay (σ i)) (projectβ s (stayFields (R.values P.official)))

  number : F.Term → Term
  number t = sub (shift 29) (embed t)
  nat : Get on 0 prelude ⇒ number (up 9 P.nat)
  nat = readField 0 refl
  int : Get on 1 prelude ⇒ number (up 6 P.signedType)
  int = readField 1 refl
  rat : Get on 2 prelude ⇒ number (F.App (F.var 1) (up 5 P.ratKey))
  rat = readField 2 refl
  flag : Get on 3 prelude ⇒ number (up 6 P.flagType)
  flag = readField 3 refl
  unitType : Get on 4 prelude ⇒ number (F.App (F.var 14) (up 19 P.unitKey))
  unitType = readField 4 refl
  unit : Get on 5 prelude ⇒ number (F.App (F.var 13) (up 19 P.unitKey))
  unit = readField 5 refl
  symbol : Get on 6 prelude ⇒ var 47
  symbol = readField 6 refl
  text : Get on 7 prelude ⇒ A
  text = readField 7 refl
  bytes : Get on 8 prelude ⇒ B
  bytes = readField 8 refl
  terminated : Get on 9 prelude ⇒ CStr
  terminated = readField 9 refl
  textKey : Get on 10 prelude ⇒ f
  textKey = readField 10 refl
  natKey : Get on 11 prelude ⇒ number (up 9 P.natSym)
  natKey = readField 11 refl
  byteKey : Get on 12 prelude ⇒ g
  byteKey = readField 12 refl

module Open (n : Nat) (f h : F.Term)
    (p : Lists.At.both n FT.⊢ f ∶ F.Pi (C.Source.text n) (F.ren suc (Lists.At.key n)))
    (q : Lists.At.both n FT.⊢ h ∶ F.Pi (C.Source.bytes n) (F.ren suc (Lists.At.key n))) where
  module A = C.Open n f h p q
  open A using (dst; θ)
  module Result = Fill dst refl refl (sub θ W.Text) (sub θ W.ByteString)
    (sub θ W.TextSym) (sub θ W.BytesSym) A.textSort A.byteSort A.textFn A.byteFn

  module Caller = Client.Use {Δ = dst} {p = Result.prelude} Result.valid
  open Result using (prelude)
  textCall : dst ⊢ App (Get on 10 prelude) (sub A.Empty.τ W.asText) ∶ Get on 6 prelude
  textCall = Caller.text Result.text A.Empty.textString
  byteCall : dst ⊢ App (Get on 12 prelude) (sub A.Empty.τ W.asBytes) ∶ Get on 6 prelude
  byteCall = Caller.bytes Result.bytes A.Empty.byteString

  wrongInput : dst ⊢ sub A.Empty.τ W.asText ∶ Get on 8 prelude → Empty
  wrongInput r = A.rejectBytes (convert r A.byteSort (raw (step Result.bytes)))

module Standard = Open 256 (C.Source.textKey 256) (C.Source.byteKey 256)
  (Lists.At.textKey 256) (Lists.At.byteKey 256)
