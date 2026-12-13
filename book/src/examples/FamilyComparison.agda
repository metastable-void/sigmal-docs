{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module FamilyComparison where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (_==_)
open import FunctionTerms
open import FunctionBinders using (Header; bind; result; signature; subHeader)
open import ConstructorExport using (arity; raiseBy)
open import FunctionTyping using (Context; nil; param; local; Valid; _⊢_∶_)
open import FunctionChecking using (yes; no; incomplete; module ReplayEvidence)
open import FunctionNormalization using (module WithBudget; bounded; exhausted; complete; compareAnswers)
import InterfaceSubstitution as Transfer
import RecordFieldComparison as Attempts
open import FamilyConstructors using (derive; replayCore; Callables; family; Result; ready; invalid; unavailable; unfinished; _>>=_)

-- Both types are formed in the same resolved context. Ask whether a fresh
-- value of the first type checks at the second.
convertTypes : Nat → Context → Term → Term → Result Bool
convertTypes fuel Γ a b with WithBudget.replay fuel (param Γ a) (ren suc b) (var 0)
... | yes _ = ready true
... | no _ = ready false
... | incomplete _ = unfinished

_and_ : Result Bool → Result Bool → Result Bool
ready true and q = q
ready false and _ = ready false
invalid and _ = invalid
unfinished and _ = unfinished
unavailable and _ = unavailable
infixr 3 _and_

module Declarations (Key : Set) where
  data Named (A : Set) : Set where
    keyed : Key → A → Named A

  -- Source constructor headers see all family binders. Core constructor
  -- headers see the first parameterCount binders, in addition to self.
  data Declaration : Set where
    decl : Header → List (Named Header) → Declaration
    coreDecl : Header → (parameterCount : Nat) → List (Named Header) → Declaration

  data Export : Set where
    exports : Declaration → (value type : Term) → Export

  -- Constructor entries are nearest binder first, as in a resolved reference.
  data Interface : Set where
    checked : Header → Nat → List (Named Term) → Interface

  -- The caller supplies the kernel's exact equality on resolved keys.
  module Using (sameKey : Key → Key → Bool) where
    open import FamilyConstructors public using (mapList)

    -- Start at the nearest constructor and return its slot and callable.
    find : ∀ {A : Set} → Key → List (Named A) → Nat → Maybe (Σ Nat (λ _ → A))
    find k [] i = nothing
    find k (keyed j a ∷ rest) i with sameKey k j
    ... | true = just (i , a)
    ... | false = find k rest (suc i)

    headers : List (Named Header) → List Header
    headers [] = []
    headers (keyed _ h ∷ rest) = h ∷ headers rest

    collect : List (Named Header) → List Term → List (Named Term) → Result (List (Named Term))
    collect [] [] acc = ready acc
    collect (keyed k _ ∷ rest) (t ∷ ts) acc with find k acc 0
    ... | just _ = invalid
    ... | nothing = collect rest ts (keyed k t ∷ acc)
    collect _ _ _ = invalid

    tableFor : Header → List (Named Header) → Callables → Result Interface
    tableFor h cs (family n ts) = collect cs ts [] >>= λ table → ready (checked h n table)

    -- Source inference makes the whole empty-family header uniform. Admission
    -- of an explicitly indexed empty family remains open in this fixture.
    coreTable : Header → List (Named Header) → Callables → Result Interface
    coreTable h [] c@(family n _) with n == arity h
    ... | true = tableFor h [] c
    ... | false = unavailable
    coreTable h cs@(_ ∷ _) c = tableFor h cs c

    prepare : Nat → Context → Declaration → Result Interface
    prepare fuel Γ (decl h cs) = derive fuel Γ h (headers cs) >>= tableFor h cs
    prepare fuel Γ (coreDecl h n cs) = replayCore fuel Γ h n (headers cs) >>= coreTable h cs

    -- Every sibling signature has the same self binder. Only its own
    -- parameters and fields extend the context inside that signature.
    entries : Nat → Context → List (Named Term) → List (Named Term) → Result Bool
    entries fuel Γ [] ys = ready true
    entries fuel Γ (keyed k a ∷ xs) ys with find k ys 0
    ... | nothing = ready false
    ... | just (_ , b) = convertTypes fuel Γ a b and entries fuel Γ xs ys

    length : ∀ {A : Set} → List A → Nat
    length [] = 0
    length (_ ∷ xs) = suc (length xs)

    sameFamily : Nat → Context → Interface → Interface → Result Bool
    sameFamily fuel Γ (checked h p xs) (checked j q ys)
      with p == q | arity h == arity j | length xs == length ys
    ... | true | true | true =
      convertTypes fuel Γ (signature h) (signature j) and
      entries fuel (param Γ (signature h)) xs ys
    ... | _ | _ | _ = ready false

    compare : Nat → Context → Declaration → Declaration → Result Bool
    compare fuel Γ left right = prepare fuel Γ left >>= λ l →
      prepare fuel Γ right >>= λ r → sameFamily fuel Γ l r

    -- Install each callable in declaration order, shifting it past the
    -- siblings already bound. Each type was derived in the outer context plus self.
    bindConstructors : Context → List (Named Term) → Context
    bindConstructors self [] = self
    bindConstructors self (keyed _ t ∷ xs) =
      param (bindConstructors self xs) (raiseBy (length xs) t)

    contextAfter : Nat → Context → List Declaration → Result Context
    contextAfter fuel Γ [] = ready Γ
    contextAfter fuel Γ (d ∷ ds) = prepare fuel Γ d >>= λ where
      (checked h _ cs) → contextAfter fuel (bindConstructors (param Γ (signature h)) cs) ds

    outerImages : Context → Nat → List Term
    outerImages nil _ = []
    outerImages (param Γ _) i = var i ∷ outerImages Γ (suc i)
    outerImages (local Γ _ _) i = var i ∷ outerImages Γ (suc i)

    -- The tail supplies the family and its outer dependencies. Resolve each
    -- source constructor independently, including two with identical types.
    correspondence : List (Named Term) → List (Named Term) → List Term → Result (List Term)
    correspondence [] _ tail = ready tail
    correspondence (keyed k _ ∷ xs) ys tail with find k ys 0
    ... | nothing = invalid
    ... | just (i , _) = correspondence xs ys tail >>= λ rest → ready (var i ∷ rest)

    normalsAgree : ∀ {Γ a b A B} → Nat → Valid Γ → Γ ⊢ a ∶ A → Γ ⊢ b ∶ B → Result Bool
    normalsAgree fuel g p q with bounded fuel g p | bounded fuel g q
    ... | exhausted _ | _ = unfinished
    ... | complete _ | exhausted _ = unfinished
    ... | complete x | complete y with compareAnswers x y
    ...   | yes _ = ready true
    ...   | no _ = ready false

    compareTerms : Nat → Context → (a A : Term) → Context → (b B : Term) → List Term → Result Bool
    compareTerms fuel Δ a A Γ b B xs
      with WithBudget.replay fuel Δ A a | Transfer.replay fuel Γ Δ B b xs
    ... | no _ | _ = invalid
    ... | _ | Attempts.invalid = invalid
    ... | incomplete _ | _ = unfinished
    ... | _ | Attempts.pending = unfinished
    ... | yes left | Attempts.done right =
      convertTypes fuel Δ A (sub (Transfer.images xs) B) and
      normalsAgree fuel (contextOK left) (resultTerm left) right
      where open ReplayEvidence.Interface

    -- The header precedes self. Every exported callable is under one self,
    -- regardless of its position in the constructor table.
    moveFamily : Sub → Interface → Interface
    moveFamily σ (checked h p cs) = checked (subHeader σ h) p (mapList move cs)
      where
        move : Named Term → Named Term
        move (keyed k t) = keyed k (sub (liftS inner σ) t)

    acrossResolved : Nat → Context → Interface → Term → Term →
                           Context → Interface → Term → Term → List Term → Result Bool
    acrossResolved fuel Δ consumer@(checked h _ ls) a A Γ producer@(checked j _ rs) b B xs =
      sameFamily fuel Δ consumer (moveFamily (Transfer.images xs) producer) and
      (correspondence rs ls tail >>= λ full →
       compareTerms fuel (bindConstructors (param Δ (signature h)) ls) a A
                         (bindConstructors (param Γ (signature j)) rs) b B full)
      where
        n = length ls
        tail = var n ∷ mapList (raiseBy (suc n)) xs

    across : Nat → Context → Interface → Term → Term → Interface → Term → Term → Result Bool
    across fuel Γ l a A r b B = acrossResolved fuel Γ l a A Γ r b B (outerImages Γ 0)

    compareExports : Nat → Context → Declaration → Term → Term → Declaration → Term → Term → Result Bool
    compareExports fuel Γ left a A right b B = prepare fuel Γ left >>= λ l →
      prepare fuel Γ right >>= λ r → across fuel Γ l a A r b B

    -- xs comes from resolution against the producer's pinned dependencies.
    -- Type checking the images cannot recover the identities by itself.
    compareImported : Nat → Context → Export → Context → Export → List Term → Result Bool
    compareImported fuel Γ (exports source b B) Δ (exports target a A) xs
      with Transfer.assignment fuel Γ Δ xs
    ... | Attempts.invalid = invalid
    ... | Attempts.pending = unfinished
    ... | Attempts.done _ = prepare fuel Γ source >>= λ producer →
      prepare fuel Δ target >>= λ consumer → acrossResolved fuel Δ consumer a A Γ producer b B xs

module Cases where
  open import FunctionConversion using (U)
  open Declarations Nat
  open Using _==_
  open FamilyConstructors.Signal using (inputs; h; implicitAck; storedAck; ackType)

  kind = result (U 0)
  point = keyed 0 (result (var 0))
  step : Term → Named Header
  step domain = keyed 1 (bind domain (result (var 1)))

  external = param nil (U 0)
  left = decl kind (point ∷ step (var 0) ∷ [])
  right = decl kind (step (var 0) ∷ point ∷ [])
  layer = decl kind (point ∷ step (var 1) ∷ [])

  exchange : compare 0 external left right ≡ ready true
  exchange = refl

  stored-external : compare 0 external left layer ≡ ready false
  stored-external = refl

  module Sort = FamilyConstructors.ResultSort

  same-result-sort : compare 4 Sort.small
    (decl Sort.h (keyed 0 Sort.keep ∷ []))
    (decl (bind (U 0) (result (U 0))) (keyed 0 Sort.keep ∷ [])) ≡ ready true
  same-result-sort = refl

  -- Both have the Zero key in slot 1. The families still have to agree.
  same-key-different-family : compareExports 0 external left (var 1) (var 2) layer (var 1) (var 2) ≡ ready false
  same-key-different-family = refl

  -- The domain of the callback is external. Its result is self on one side
  -- and external on the other, under the callback's argument binder.
  callback : Term → Declaration
  callback target = decl kind (point ∷ step (Pi (var 1) target) ∷ [])

  selected-external : compare 0 external (callback (var 1)) (callback (var 2)) ≡ ready false
  selected-external = refl

  alias = decl kind (step (Let (U 0) (var 0) (var 0)) ∷ point ∷ [])
  insufficient : compare 0 external left alias ≡ unfinished
  insufficient = refl
  transparent-domain : compare 2 external left alias ≡ ready true
  transparent-domain = refl

  -- Both callables take a code and return Signal at that code. The first
  -- takes a uniform parameter; the second stores its argument as a field.
  uniform = decl h (keyed 0 implicitAck ∷ [])
  stored = decl h (keyed 0 storedAck ∷ [])
  changed-role : compare 0 inputs uniform stored ≡ ready false
  changed-role = refl

  stored-callable : derive 0 inputs h (storedAck ∷ []) ≡ ready (family 0 (ackType ∷ []))
  stored-callable = refl

  -- In the explicit indexed declaration, the stored code is in scope in
  -- the result. There is no separate header variable for that index.
  storedCore = coreDecl h 0 (keyed 0 (bind (var 2) (result (App (var 1) (var 0)))) ∷ [])
  source-and-core : compare 0 inputs stored storedCore ≡ ready true
  source-and-core = refl

  same-callable-different-role : compare 0 inputs uniform storedCore ≡ ready false
  same-callable-different-role = refl

  duplicate-core-key : prepare 0 external (coreDecl kind 0 (point ∷ point ∷ [])) ≡ invalid
  duplicate-core-key = refl

  empty-source-split : compare 0 inputs (decl h []) (coreDecl h 1 []) ≡ ready true
  empty-source-split = refl

  empty-indexed-split : prepare 0 inputs (coreDecl h 0 []) ≡ unavailable
  empty-indexed-split = refl

  module Callback = FamilyConstructors.RecordedParameters
  tip = bind (var 3) (result (Callback.at 2 1 0))
  tree = coreDecl Callback.h 1 (keyed 0 tip ∷ keyed 1 (Callback.step 1) ∷ [])

  open import FunctionNormalization using (outcome; Outcome; accepted; rejected)
  callStep : Nat → Nat → Result Outcome
  callStep tag index = prepare 0 inputs tree >>= λ where
    (checked header _ cs) →
      let Δ = bindConstructors (param inputs (signature header)) cs
          -- Extend with a fresh tag. Slots are tag, Step, Tip, D, z, N.
          call = App (App (var 1) (var 0)) (App (var 2) (var 0))
      in ready (outcome (WithBudget.replay 0 (param Δ (var 4)) (Callback.at 3 tag index) call))

  callback-call : callStep 0 4 ≡ ready accepted
  callback-call = refl

  exchanged-result : callStep 4 0 ≡ ready rejected
  exchanged-result = refl

  -- Under index, self, hi, lo, N, both result indices have type N.
  points = param inputs (var 1)
  indexed : Nat → Declaration
  indexed i = decl (bind (var 2) kind) (keyed 0 (result (App (var 1) (var i))) ∷ [])
  different-index : compare 0 points (indexed 2) (indexed 3) ≡ ready false
  different-index = refl

  duplicate : compare 0 external (decl kind (point ∷ point ∷ [])) left ≡ invalid
  duplicate = refl

  missing-key : compare 0 external left (decl kind (point ∷ [])) ≡ ready false
  missing-key = refl

  extra-key : compare 0 external (decl kind (point ∷ [])) left ≡ ready false
  extra-key = refl

  illTyped = decl kind (step (Let (U 0) (U 0) (var 1)) ∷ point ∷ [])
  invalid-before-conversion : compare 3 external left illTyped ≡ invalid
  invalid-before-conversion = refl

  -- Zero, Next, Skip all share their owner. Next and Skip also have the
  -- same callable type. Match a constructor in both function and argument.
  skip = keyed 2 (bind (var 0) (result (var 1)))
  treeL = decl kind (point ∷ step (var 0) ∷ skip ∷ [])
  treeR = decl kind (skip ∷ point ∷ step (var 0) ∷ [])
  applyStep : Nat → Nat → Term
  applyStep f x = App (var f) (var x)

  across-orders : compareExports 0 nil treeL (applyStep 1 2) (var 3)
                                       treeR (applyStep 0 1) (var 3) ≡ ready true
  across-orders = refl

  other-step : compareExports 0 nil treeL (applyStep 1 2) (var 3)
                                    treeR (applyStep 2 1) (var 3) ≡ ready false
  other-step = refl

  -- Mark stores no fields but takes a type parameter. X and Y are two
  -- different opaque types under the same outer context.
  types = param (param nil (U 0)) (U 0)
  marker = decl (bind (U 0) kind) (keyed 0 (result (App (var 1) (var 0))) ∷ [])
  atType : Nat → Nat → Result Bool
  atType i j = compareExports 0 types marker (App (var 0) (var i)) (App (var 1) (var i))
                                      marker (App (var 0) (var j)) (App (var 1) (var j))

  same-parameter : atType 3 3 ≡ ready true
  same-parameter = refl

  distinct-parameters : atType 3 2 ≡ ready false
  distinct-parameters = refl
