{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module PreludeWrappers where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import Agda.Builtin.String using (String)
open import FunctionConversion using (Empty)
open import ClosedSymbols using (Key)
open import FirstLabels using (module Initial)
open import IntegerProfile using (spell)
open import RecordFieldComparison using (Attempt; done; andThen)
open import RawTerms true
open import RawConversion true using (U)
open import RawTyping true
open import RecordReplay using (replay; accepted; rejected)
open import RecordChecking using (module Run)
open import RawChecking true using (module ReplayEvidence)
open ReplayEvidence.Interface using (contextOK; resultTerm)
open import StringKeyAdapter using (module Link)
open import RecordImports using (images)
open import TargetEmbedding using (embed)
import SequenceLiterals as Seq
import RecordKeyReplay as Keys
import StringKeyWrapper as W

-- The joint table starts with the thirteen fields in PreludeReplay.schema.
resolve : List String → Attempt (List (Key Empty))
resolve [] = done []
resolve (s ∷ ss) = andThen (Initial.label (spell s)) λ k →
  andThen (resolve ss) λ ks → done (k ∷ ks)

exports = resolve ("Nat" ∷ "Int" ∷ "Rat" ∷ "Bool" ∷ "Unit" ∷ "unit" ∷ "Sym" ∷
  "Text" ∷ "ByteString" ∷ "CString" ∷ "TextSym" ∷ "NatSym" ∷ "BytesSym" ∷ [])
keys : Σ (List (Key Empty)) λ ks → exports ≡ done ks
keys = _ , refl
open Seq.Lists using (_++_)
table = fst keys ++ (fst W.scalars ∷ fst W.octets ∷ [])

scalars : W.Labels.slot {table = table} (Keys.onRight (fst keys) Keys.here) ≡ 13
scalars = refl
octets : W.Labels.slot {table = table} (Keys.onRight (fst keys) (Keys.later Keys.here)) ≡ 14
octets = refl

module T = W.At 13
module B = W.At 14

-- Specialize the same checked Wrap step to each payload.
beforeText : T.installed (embed W.Step.lhs) ≡ accepted
beforeText = refl
afterText : T.installed (embed W.Step.rhs) ≡ accepted
afterText = refl
beforeBytes : B.installed (embed W.Step.lhs) ≡ accepted
beforeBytes = refl
afterBytes : B.installed (embed W.Step.rhs) ≡ accepted
afterBytes = refl

-- Sym, two brands, two element lists and their conversions to Sym.
lists = param (param (param (param (param nil (U 0)) (var 0)) (var 1)) (U 0)) (U 0)
inputs = param (param lists (Pi (var 1) (var 5))) (Pi (var 1) (var 6))
textArgs = images W.inputs (var 1 ∷ var 3 ∷ var 5 ∷ var 6 ∷ [])
byteArgs = images W.inputs (var 0 ∷ var 2 ∷ var 4 ∷ var 6 ∷ [])
lift = liftS inner
kind = sub textArgs W.kind
wrap = sub (lift textArgs) W.wrap
textElim = sub (lift (lift textArgs)) T.elim
byteElim = ren suc (sub (lift (lift byteArgs)) B.elim)
both = param (param (param (param inputs kind) wrap) textElim) byteElim

-- The two eliminators occupy slots 1 and 0. Wrap is at 2, the family at 3.
text : Sub
text i = ren suc (lift (lift (lift textArgs)) i)
bytes = lift (λ i → ren suc (lift (lift byteArgs) i))
Text = sub text (ren suc T.box)
ByteString = sub bytes (ren suc B.box)
TextSym = sub text T.adapter
BytesSym = sub bytes B.adapter
textType = Pi Text (var 11)
byteType = Pi ByteString (var 11)

textOK : replay 6 both textType TextSym ≡ accepted
textOK = refl
byteOK : replay 6 both byteType BytesSym ≡ accepted
byteOK = refl

swapped : replay 6 both textType BytesSym ≡ rejected
swapped = refl

-- Hold the list and converter fixed. Change one feature of Text at a time.
wrongField = sub text (App (App (var 0) T.motive)
  (Lam (ren suc T.row) (var 7) (App (var 4) (Get on 14 (var 0)))))
badProjection : replay 6 both textType wrongField ≡ rejected
badProjection = refl

copy = App (App (var 3) (var 8)) (sub text (ren suc T.row))
copyIsType : replay 6 both (U 0) copy ≡ accepted
copyIsType = refl
badBrand : replay 6 both (Pi copy (var 11)) TextSym ≡ rejected
badBrand = refl

-- Wrap each list with the same constructor and its own payload field.
client = param (param both (var 7)) (var 7)
call : Sub → Nat → Sub
call σ i = consSub (var i) (λ j → ren suc (ren suc (σ j)))
asText = sub (call text 1) T.wrapped
asBytes = sub (call bytes 0) B.wrapped
onText = App (ren suc (ren suc TextSym)) asText
onBytes = App (ren suc (ren suc BytesSym)) asBytes

textCall : replay 6 client (var 12) onText ≡ accepted
textCall = refl
byteCall : replay 6 client (var 12) onBytes ≡ accepted
byteCall = refl

textForm : replay 6 both (U 0) Text ≡ accepted
textForm = refl
byteForm : replay 6 both (U 0) ByteString ≡ accepted
byteForm = refl
textValue : replay 6 client (ren suc (ren suc Text)) asText ≡ accepted
textValue = refl
byteValue : replay 6 client (ren suc (ren suc ByteString)) asBytes ≡ accepted
byteValue = refl

textChecked = Link.evidence (Run.replay 6 both textType TextSym) textOK
byteChecked = Link.evidence (Run.replay 6 both byteType BytesSym) byteOK

module Install {Γ : Context} {σ : Sub} (g : Valid Γ) (m : Assigns inputs Γ σ) where
  dst = param (param (param (param Γ (sub σ kind)) (sub (lift σ) wrap))
    (sub (lift (lift σ)) textElim)) (sub (lift (lift (lift σ))) byteElim)
  θ = lift (lift (lift (lift σ)))
  family = underP kind m
  constructor′ = underP wrap family
  first = underP textElim constructor′
  loaded : Assigns both dst θ
  loaded = underP byteElim first
  extend : Valid both → Valid dst
  extend (param✓ (param✓ (param✓ (param✓ _ p) q) r) s) =
    param✓ (param✓ (param✓ (param✓ g (substitute m p)) (substitute family q))
      (substitute constructor′ r)) (substitute first s)

  valid = extend (contextOK textChecked)
  textSort : dst ⊢ sub θ Text ∶ U 0
  textSort = substitute loaded (resultTerm (Link.evidence (Run.replay 6 both (U 0) Text) textForm))
  byteSort : dst ⊢ sub θ ByteString ∶ U 0
  byteSort = substitute loaded (resultTerm (Link.evidence (Run.replay 6 both (U 0) ByteString) byteForm))

  textFn : dst ⊢ sub θ TextSym ∶ sub θ textType
  textFn = substitute loaded (resultTerm textChecked)
  byteFn : dst ⊢ sub θ BytesSym ∶ sub θ byteType
  byteFn = substitute loaded (resultTerm byteChecked)

  module Use (x y : Term) (a : dst ⊢ x ∶ θ 7) (b : dst ⊢ y ∶ θ 6) where
    τ = consSub y (consSub x θ)
    args : Assigns client dst τ
    args = assignParam (assignParam loaded a) b
    textString : dst ⊢ sub τ asText ∶ sub θ Text
    textString = substitute args (resultTerm
      (Link.evidence (Run.replay 6 client (ren suc (ren suc Text)) asText) textValue))
    byteString : dst ⊢ sub τ asBytes ∶ sub θ ByteString
    byteString = substitute args (resultTerm
      (Link.evidence (Run.replay 6 client (ren suc (ren suc ByteString)) asBytes) byteValue))

    textResult : dst ⊢ sub τ onText ∶ θ 10
    textResult = substitute args (resultTerm (Link.evidence (Run.replay 6 client (var 12) onText) textCall))
    byteResult : dst ⊢ sub τ onBytes ∶ θ 10
    byteResult = substitute args (resultTerm (Link.evidence (Run.replay 6 client (var 12) onBytes) byteCall))
