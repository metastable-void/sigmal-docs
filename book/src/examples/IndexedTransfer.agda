{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module IndexedTransfer where

open import FunctionTerms
open import FunctionConversion using (U)
open import FunctionTyping using (Context; nil; param; local)
open import FunctionNormalization using (module WithBudget; outcome; accepted)
open import HandleTransfer using (Role; packet; copyField; moveField; saveFn; transferFn; checkWithBudget;
                                 checked; transferred; retained; unavailable; unsupported; illTyped)

-- Oldest first: H, output packet type, input packet type, Stamp, pass.
-- Ordinary repacking uses one packet type. An input carrying a stamp for the
-- result of pass has its own type and need not be constructible by pack.
base = param (param nil (U 0)) (U 0)
samePacket = local base (U 0) (var 0)
separateInput = param base (U 0)

withStamp : Context → Context
withStamp types = param types (Pi (var 2) (U 0))

passType = Pi (var 3) (var 4)
opaquePass = λ types → param (withStamp types) passType
identityPass = local (withStamp samePacket) passType (Lam (var 3) (var 4) (var 0))

-- pack : (x : H) → Stamp x → Output. Both accessors take an Input.
client : Context → Term → Context
client withPass index = param withAccessors (var 5)
  where
    packType = Pi (var 4) (Pi (App (var 2) (var 0)) (var 5))
    withPack = param withPass packType
    withHandle = param withPack (Pi (var 3) (var 6))
    withAccessors = param withHandle (Pi (var 4) (App (var 4) index))

originalIndex = App (var 1) (var 0)
returnedIndex = App (var 3) originalIndex
ordinary = client (opaquePass samePacket) originalIndex

-- Nearest first: q, stamp, handle, pack, pass, Stamp, Input, Output, H.
-- The client assumes checked accessor and packing contracts.
roles : List Role
roles = packet ∷ copyField ∷ moveField ∷ saveFn ∷ transferFn ∷ []

-- moved = source; saved : Stamp moved = q.stamp; pack destination saved.
body : Term → Term → Term
body source destination = Let (var 8) source
  (Let (App (var 6) (var 0)) (App (var 2) (var 1))
    (App (App (var 5) destination) (var 0)))

direct = App (var 2) (var 0)
viaPass = App (var 4) direct
newOwner = var 1
oldField = App (var 4) (var 2)
returnParent = Let (var 8) direct (var 1)

checkClient = λ Γ → checkWithBudget 3 Γ roles 0 (var 7)
coreVerdict = λ t → outcome (WithBudget.replay 3 ordinary (var 7) t)

forward : checkClient ordinary (body direct newOwner) ≡ checked transferred
forward = refl

old-field-types : coreVerdict (body direct oldField) ≡ accepted
old-field-types = refl

old-field-spent : checkClient ordinary (body direct oldField) ≡ checked unavailable
old-field-spent = refl

parent-types : coreVerdict returnParent ≡ accepted
parent-types = refl

partial-parent-unavailable : checkClient ordinary returnParent ≡ checked unavailable
partial-parent-unavailable = refl

-- Whole-record transfers from an intact packet lie outside this usage fragment.
intact-parent : checkClient ordinary (var 0) ≡ checked unsupported
intact-parent = refl

opaque-result : checkClient ordinary (body viaPass newOwner) ≡ illTyped
opaque-result = refl

preparedInput = client (opaquePass separateInput) returnedIndex
stamp-for-returned-value : checkClient preparedInput (body viaPass newOwner) ≡ checked transferred
stamp-for-returned-value = refl

visible-identity : checkClient (client identityPass originalIndex) (body viaPass newOwner)
                 ≡ checked transferred
visible-identity = refl

module RepeatedSelection where
  open import Agda.Builtin.Bool using (true; false)
  open import FunctionConversion using (_⇒_; zeta; stay)
  open import RecordFieldComparison using (Attempt; contains; keys; andThen; invalid; done)
  open import RecordInitializers using (Written; start; add; entries; fromOuter; wrap)

  stampType = App (var 5) direct
  stampValue = App (var 1) (var 0)

  -- Keys 0 and 1 select handle and stamp in the outer packet q.
  -- Only destination names share the namespace checked for duplicate bindings.
  select : Written → Nat → Nat → Attempt Written
  select earlier k name with contains name (keys (entries 0 earlier))
  ... | true = invalid
  ... | false = byKey k
    where
      bind : Term → Term → Attempt Written
      bind A v = done (add earlier name (ren (fromOuter earlier) A) (ren (fromOuter earlier) v))
      byKey : Nat → Attempt Written
      byKey 0 = bind (var 8) direct
      byKey 1 = bind stampType stampValue
      byKey _ = invalid

  -- Select k as a and j as b, then return a.
  two : Nat → Nat → Nat → Nat → Attempt Term
  two k a j b = andThen (select start k a) λ first →
    andThen (select first j b) λ both → done (wrap both (var 1))

  check : Term → Attempt Term → Attempt HandleTransfer.Result
  check T code = andThen code (λ t → done (checkWithBudget 3 ordinary roles 0 T t))

  duplicate-name : two 0 2 1 2 ≡ invalid
  duplicate-name = refl

  missing-field : two 0 2 3 4 ≡ invalid
  missing-field = refl

  copy-twice : check stampType (two 1 2 1 3) ≡ done (checked retained)
  copy-twice = refl

  move-once : check (var 8) (two 0 2 1 3) ≡ done (checked transferred)
  move-once = refl

  move-types : andThen (two 0 2 0 3) (λ t → done (outcome (WithBudget.replay 3 ordinary (var 8) t)))
             ≡ done accepted
  move-types = refl

  move-twice : check (var 8) (two 0 2 0 3) ≡ done (checked unavailable)
  move-twice = refl

  -- Substituting both locals leaves the first projection, for any such terms.
  first-result : ∀ A p B q → Let A p (Let B q (var 1)) ⇒ p
  first-result A p B q = zeta (stay p) (zeta (stay q) (stay (var 1)))

module SuppliedStamp {H : Set} (Stamp : H → Set) (pass : H → H) where
  open import Agda.Builtin.Sigma using (Σ; _,_)

  Input = Σ H (λ h → Stamp (pass h))
  Output = Σ H Stamp

  repack : Input → Output
  repack (h , stamp) = pass h , stamp

-- A concrete counterexample to indexing by the ownership grant alone.
module ChangedMark (Grant : Set) where
  open import Agda.Builtin.Bool using (Bool; true; false)
  open import NaturalCoverage using (Empty)

  record Handle : Set where
    constructor ticket
    field
      grant : Grant
      marked : Bool
  open Handle

  reissue : Handle → Handle
  reissue h = ticket (grant h) false

  same-grant : (h : Handle) → grant (reissue h) ≡ grant h
  same-grant h = refl

  data Mark : Bool → Set where
    current : Mark true

  Stamp : Handle → Set
  Stamp h = Mark (marked h)

  unmarked : Mark false → Empty
  unmarked ()

  no-update : (g : Grant) → ((h : Handle) → Stamp h → Stamp (reissue h)) → Empty
  no-update g update = unmarked (update (ticket g true) current)

  -- A producer that sets the mark can supply a stamp at the returned value.
  -- The input handle is unmarked; an original-value stamp would be impossible.
  open import Agda.Builtin.Sigma using (_,_)

  remark : Handle → Handle
  remark h = ticket (grant h) true

  module Prepared = SuppliedStamp Stamp remark

  issued : (g : Grant) → Prepared.Input
  issued g = ticket g false , current

  delivers : (g : Grant) → Prepared.repack (issued g) ≡ (ticket g true , current)
  delivers g = refl

module Transport where
  open import RecordRebuild using (transport)
  open import NaturalCoverage using (Unit; unit; Empty)
  open import Agda.Builtin.Bool using (Bool; true; false)

  keepFact : {A G : Set} (P : A → Set) (Holds : (i : A) → P i → G → Set)
             {x y : A} (v : P x) (g : G) → Holds x v g → (e : x ≡ y) →
             Holds y (transport P e v) g
  keepFact P Holds v g h refl = h

  -- Read an identifier from an indexed value. The identifier stays fixed
  -- under transport, including when the equality witness is a variable.
  identifier : {A G : Set} (P : A → Set) (grantOf : (i : A) → P i → G)
               {x y : A} (v : P x) (e : x ≡ y) →
               grantOf y (transport P e v) ≡ grantOf x v
  identifier P grantOf {x} v e =
    keepFact P (λ i w g → grantOf i w ≡ g) v (grantOf x v) refl e

  -- At a reflexive index, changing the identifier would have to turn a
  -- witness for true into one for false, even with just one payload value.
  data Charged : Bool → Set where
    original : Charged true

  wrong : Charged false → Empty
  wrong ()

  wrong-identifier :
    ((P : Unit → Set) (Holds : (i : Unit) → P i → Bool → Set)
     (x y : Unit) (v : P x) (g g′ : Bool) → Holds x v g → (e : x ≡ y) →
     Holds y (transport P e v) g′) → Empty
  wrong-identifier change =
    wrong (change (λ _ → Unit) (λ _ _ g → Charged g) unit unit unit true false original refl)
