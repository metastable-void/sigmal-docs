{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module StringKeyWrapper where

module Step where
  open import Agda.Builtin.Sigma using (Σ; _,_; fst)
  open import Agda.Builtin.Maybe using (just; nothing)
  open import FunctionTerms
  open import FunctionTyping using (Context; param)
  open import FunctionConversion using (U)
  open import FamilyConstructors using (Result; ready; invalid; _>>=_)
  open import WrapperStep using (wrap; module At; module K) renaming (module Step to Constructor)
  open import NominalWrapperReplay using (outerContext)
  open K.D using (keyed)
  module W = At 0

  -- Add a method g : R → Sym to the wrapper context.
  method = Pi (var 1) (var 7)
  locals = var 2 ∷ var 3 ∷ U 0 ∷ var 0 ∷ method ∷ []
  ps = var 3 ∷ var 2 ∷ []
  motive = Lam (ren suc W.Id) (U 0) (var 8)
  arms = keyed (fst wrap) (var 0) ∷ []
  module Client = W.R.Client locals ps
  module Check = Constructor.Run 6 outerContext W.family 2 W.cs 0 locals ps motive []
  value = ren suc (W.use (var 2))
  module Call = Client.Call motive [] value
  lhs = Call.term (var 0 ∷ [])
  rhs = App (var 1) (var 2)

  generated : Result (Σ Context λ _ → Term)
  generated = Call.check arms >>= λ a → ready
    (Client.Instance.context (Call.Application.client a) ,
     Call.term (K.arguments (Call.Application.order a)))
  ctx = param (param W.Γ method) (ren suc W.elim)
  sameType : generated ≡ ready (ctx , lhs)
  sameType = refl
  computes : Check.run value arms ≡ ready (just rhs)
  computes = refl
  otherBrand : Check.run (ren suc (W.use (var 3))) arms ≡ invalid
  otherBrand = refl

  module Neutral = Constructor.Run 6 outerContext W.family 2 W.cs 0
    (var 2 ∷ var 3 ∷ U 0 ∷ var 0 ∷ method ∷ ren suc W.Id ∷ [])
    (var 4 ∷ var 3 ∷ []) (ren suc motive) []
  waits : Neutral.run (var 0) (keyed (fst wrap) (var 1) ∷ []) ≡ ready nothing
  waits = refl

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import FunctionConversion using (Empty)
open import ClosedSymbols using (Key)
open import FirstLabels using (module Initial)
open import IntegerProfile using (spell)
import RecordKeyReplay as Keys
import RecordFieldComparison as Compare
open import RawTerms true
open import RawConversion true using (U; _⇒_; atom; beta; stay; _▸_; done; keep; projectβ; first; none)
open import RawTyping true using (param; nil)
open import RecordReplay using (outcome; accepted; rejected; replay)
open import RecordImports using (images; plan)
open import NestedChecking using (module Requests; limited)
open import TargetEmbedding using (embed)
open import FunctionEmbedding using (context)

-- Sym, the string brand, the list type, and the conversion of a list to a key.
inputs = param (param (param (param nil (U 0)) (var 0)) (U 0)) (Pi (var 0) (var 3))

-- Install the public wrapper family and its sole constructor.
kind = Pi (var 3) (Pi (U 0) (U 0))
wrap = Pi (var 4) (Pi (U 0) (Pi (var 0) (App (App (var 3) (var 2)) (var 1))))
base = param (param inputs kind) wrap

-- Resolve each key in its own one-field table before sharing the code for slot zero.
octets : Σ (Key Empty) λ k → Initial.label (spell "octets") ≡ Compare.done k
octets = _ , refl
scalars : Σ (Key Empty) λ k → Initial.label (spell "scalars") ≡ Compare.done k
scalars = _ , refl

slot = 0
module Labels = Keys.Labels Initial.K.equal
byteSlot : Labels.slot {table = fst octets ∷ []} Keys.here ≡ slot
byteSlot = refl
textSlot : Labels.slot {table = fst scalars ∷ []} Keys.here ≡ slot
textSlot = refl

noOctets : Keys.Member (fst octets) (fst scalars ∷ []) → Empty
noOctets (Keys.later ())
noScalars : Keys.Member (fst scalars) (fst octets ∷ []) → Empty
noScalars (Keys.later ())

-- A shared table can assign this field a different number.
module At (k : Nat) where
  row = RCons on k (var 3) (RNil on)
  box = App (App (var 1) (var 4)) row
  methodType = Pi (ren suc row) (App (var 1)
    (App (App (App (var 2) (var 6)) (ren suc (ren suc row))) (var 0)))
  elim = Pi (Pi box (U 0)) (Pi methodType
    (Pi (ren suc (ren suc box)) (App (var 2) (var 0))))
  source = param base elim

  -- Match Wrap r, project its field and run the list conversion.
  motive = Lam (ren suc box) (U 0) (var 7)
  method = Lam (ren suc row) (var 7) (App (var 4) (Get on k (var 0)))
  adapter = App (App (var 0) motive) method
  claim = Pi (ren suc box) (var 7)

  -- Add x : A. The concrete payload is the record holding x.
  payload = Rec on (k ∷ []) (ren suc (ren suc row)) (var 0 ▹ end)
  wrapped = App (App (App (var 2) (var 6)) (ren suc (ren suc row))) payload

  args = var 1 ∷ ren suc method ∷ payload ∷ ren suc (ren suc row) ∷ var 6 ∷
         var 6 ∷ var 2 ∷ var 3 ∷ var 7 ∷ []
  σ = images (context Step.ctx) args

  -- Check the substitution for both sides of the generated constructor step.
  installed : Term → RecordReplay.Verdict
  installed t = outcome (Requests.run (limited 6) (plan (context Step.ctx) (var 8) t
                          (param source (var 4)) args (var 7)))

  match : sub σ (embed Step.lhs) ≡ App (ren suc adapter) wrapped
  match = refl

  branch : sub σ (embed Step.rhs) ≡ App (ren suc method) payload
  branch = refl

  read : App (ren suc method) payload ⇒ App (var 4) (Get on k payload)
  read = beta (stay _) (stay _)
  finish : App (var 4) (Get on k payload) ⇒ App (var 4) (var 0)
  finish = keep (atom ▸ projectβ (first refl none) (atom ▸ done) ▸ done)

open At slot public

ok : replay 6 source claim adapter ≡ accepted
ok = refl
wrongField : replay 6 source claim (App (App (var 0) motive)
    (Lam (ren suc row) (var 7) (App (var 4) (Get on 1 (var 0))))) ≡ rejected
wrongField = refl

unwrapped : replay 6 (param source (var 4)) (var 7) (App (ren suc adapter) payload) ≡ rejected
unwrapped = refl

-- Keep the row and data fixed and change only the brand.
another = param (param source (var 4)) (var 7)
sameRow = ren suc (ren suc (ren suc row))
other = App (App (App (var 3) (var 0)) sameRow) (ren suc payload)
otherType : replay 6 another (App (App (var 4) (var 0)) sameRow) other ≡ accepted
otherType = refl
foreignBrand : replay 6 another (var 8)
               (App (ren suc (ren suc adapter)) other) ≡ rejected
foreignBrand = refl

before : installed (embed Step.lhs) ≡ accepted
before = refl
after : installed (embed Step.rhs) ≡ accepted
after = refl
