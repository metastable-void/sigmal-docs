{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module EliminationReplay where

open import FunctionTerms
open import FunctionBinders using (bind; result)
open import FunctionTyping using (nil; param; local)
open import FunctionConversion using (U)
open import FunctionNormalization using (natEq)
open import ClosedSymbols using (natural; bytes) renaming (local to site)
open import FamilyConstructors using (Result; ready; invalid; unavailable; unfinished; _>>=_)
open import KeyedElimination using (module Using)
import ConstructorSlots
module Slots = ConstructorSlots.Using natEq
open Using natEq
open D using (Named; keyed)

-- Return the actual checked term, including its fresh eliminator reference.
run : ∀ k Γ h p cs j locals ps M bs ix v → Result Term
run k Γ h p cs j locals ps M bs ix v =
  let module R = Replay k Γ h p cs j
      module Call = R.Client.Call locals ps M ix v
  in Call.check bs >>= λ a → ready (Call.term (arguments (Call.Application.order a)))

kind = result (U 0)
tip = result (var 0)
left right other : Key
left = natural 0
right = site 0
other = bytes []

module Twins where
  lr = keyed left tip ∷ keyed right tip ∷ []
  rl = keyed right tip ∷ keyed left tip ∷ []
  arms = keyed left (var 1) ∷ keyed right (var 0) ∷ []
  reversed = keyed right (var 0) ∷ keyed left (var 1) ∷ []

  -- Under T, L, R add P : T → U 0, a : P L, b : P R.
  locals = Pi (var 2) (U 0) ∷ App (var 0) (var 2) ∷ App (var 1) (var 2) ∷ []
  call : List (Named Term) → Result Term
  call bs = run 0 nil kind 0 lr 0 locals [] (var 2) bs [] (var 4)

  exact : Nat → Nat → Nat → Term
  exact a b v = App (App (App (App (var 0) (var 3)) (var a)) (var b)) (var v)

  direct : call arms ≡ ready (exact 2 1 5)
  direct = refl
  exchange : call reversed ≡ ready (exact 2 1 5)
  exchange = refl

  -- Exchange the declarations too. The abstract eliminator now expects b before a.
  new-locals = Pi (var 2) (U 0) ∷ App (var 0) (var 1) ∷ App (var 1) (var 3) ∷ []
  new-order : run 0 nil kind 0 rl 0 new-locals [] (var 2) arms [] (var 3) ≡ ready (exact 1 2 4)
  new-order = refl

  wrong = keyed left (var 1) ∷ keyed right (var 1) ∷ []
  skipped : call wrong ≡ invalid
  skipped = refl
  missing : call (keyed left (var 1) ∷ []) ≡ invalid
  missing = refl
  extra : call (keyed other (var 1) ∷ arms) ≡ invalid
  extra = refl
  duplicate : call (keyed left (var 1) ∷ keyed left (var 0) ∷ []) ≡ invalid
  duplicate = refl
  unknown : call (keyed left (var 1) ∷ keyed other (var 0) ∷ []) ≡ invalid
  unknown = refl
  wrong-level : run 0 nil kind 0 lr 1 locals [] (var 2) arms [] (var 4) ≡ invalid
  wrong-level = refl

  module Pair = Replay 0 nil kind 0 lr 0

  -- Pin both positions for any table accepted for this pair, including under P, a and b.
  constructor-order : ∀ (f : Pair.Family) →
    references lr (Pair.Family.table f) 3 [] [] ≡ ready (var 3 ∷ var 4 ∷ [])
  constructor-order f = Slots.exact (Slots.Evidence.slots f) 3 [] []

  branch-order : Pair.Family →
    (align lr reversed >>= λ o → ready (arguments o)) ≡ ready (var 1 ∷ var 0 ∷ [])
  branch-order f = Slots.Evidence.aligned f (next first (next first none)) swap

  -- The keys determine which of two identically typed entries to specialize.
  table = keyed right (var 0) ∷ keyed left (var 0) ∷ []
  flipped = keyed left (var 0) ∷ keyed right (var 0) ∷ []
  slots : references lr table 3 [] [] ≡ ready (var 3 ∷ var 4 ∷ [])
  slots = refl
  moved : references lr flipped 3 [] [] ≡ ready (var 4 ∷ var 3 ∷ [])
  moved = refl
  absent : references lr (keyed right (var 0) ∷ []) 3 [] [] ≡ invalid
  absent = refl

  -- A constant motive accepts both orders, so pin the actual application.
  constantM = Lam (var 2) (U 0) (var 3)
  alias = local nil (U 1) (U 0)
  fixed : Nat → Result Term
  fixed k = run k alias kind 0 lr 0 [] [] constantM reversed [] (var 1)
  low : fixed 0 ≡ unfinished
  low = refl
  -- Coverage is known before verifying the client's transparent dependency.
  missing-before-conversion : run 0 alias kind 0 lr 0 [] [] constantM [] [] (var 1) ≡ invalid
  missing-before-conversion = refl
  abstract-reference : fixed 4 ≡
    ready (App (App (App (App (var 0) (ren suc constantM)) (var 2)) (var 1)) (var 2))
  abstract-reference = refl

  duplicate-key : Replay.prepare 0 nil kind 0 (keyed left tip ∷ keyed left tip ∷ []) 0 ≡ invalid
  duplicate-key = refl
  duplicate-different : Replay.prepare 0 nil kind 0
    (keyed left tip ∷ keyed left (bind (var 0) (result (var 1))) ∷ []) 0 ≡ invalid
  duplicate-different = refl

module Equality where
  h = bind (U 0) (bind (var 0) (bind (var 1) kind))
  ctor = result (App (App (App (var 2) (var 1)) (var 0)) (var 0))
  cs = keyed left ctor ∷ []
  -- Under Eq and Refl, bind A : U 0, x : A and y : A.
  locals = U 0 ∷ var 0 ∷ var 1 ∷ []
  ps = var 2 ∷ var 1 ∷ []
  xs = var 1 ∷ []
  proof = App (App (var 3) (var 2)) (var 1)
  at = App (App (App (var 5) (var 3)) (var 2)) (var 0)
  motive = Lam (var 2) (Pi at (U 0)) (Lam at (U 0) (var 4))
  call : List Term → List Term → Result Term
  call params ix = run 4 nil h 2 cs 0 locals params motive (keyed left (var 1) ∷ []) ix proof
  good : call ps xs ≡ ready (App (App (App (App (var 0) (ren suc motive)) (var 2)) (var 2)) (ren suc proof))
  good = refl
  -- Refl is the only constructor. In the client it sits under y, x and A.
  module Client = Replay.Client 4 nil h 2 cs 0 locals ps
  instantiated : ∀ a → Client.Instance.σ a 0 ≡ proof
  instantiated a = Slots.Actual.at-slot a Slots.head

  wrong-index : call ps (var 0 ∷ []) ≡ invalid
  wrong-index = refl
  missing-index : call ps [] ≡ invalid
  missing-index = refl
  extra-index : call ps (var 1 ∷ xs) ≡ invalid
  extra-index = refl
  reversed : call (var 1 ∷ var 2 ∷ []) xs ≡ invalid
  reversed = refl
  missing : call (var 2 ∷ []) xs ≡ invalid
  missing = refl
  extra : call (var 2 ∷ ps) xs ≡ invalid
  extra = refl

module Empty where
  h = bind (U 0) kind
  locals = U 0 ∷ App (var 1) (var 0) ∷ []
  motive = Lam (App (var 2) (var 1)) (U 0) (var 2)
  call : Nat → List (Named Term) → Result Term
  call p bs = run 2 nil h p [] 0 locals (var 1 ∷ []) motive bs [] (var 0)
  none-needed : call 1 [] ≡ ready (App (App (var 0) (ren suc motive)) (var 1))
  none-needed = refl
  stray : call 1 (keyed left (var 0) ∷ []) ≡ invalid
  stray = refl
  indexed : call 0 [] ≡ unavailable
  indexed = refl
  indexed-first : call 0 (keyed left (var 0) ∷ []) ≡ unavailable
  indexed-first = refl

module Recursive where
  open import FamilyConstructors using (module Signal; module RecordedParameters)
  open RecordedParameters using (h; step; at)
  cs = keyed left (bind (var 3) (result (at 2 1 0))) ∷ keyed right (step 1) ∷ []
  -- Newest first: Step, Tip, D, z, N. Use z for the uniform tag.
  z = var 3
  family = at 3 4 0
  motive = Lam (var 4) (Pi family (U 0)) (Lam family (U 0) (var 6))
  base = Lam (var 4) (var 5) (var 0)
  children = Pi (var 4) family
  ih = Pi (var 5) (var 6)
  branch : Term → Term
  branch t = Lam children (Pi ih (var 6)) (Lam ih (var 6) t)
  use = branch (App (var 0) (var 5))
  value = App (App (var 0) z) (App (var 1) z)
  call : Term → Result Term
  call b = run 8 Signal.inputs h 1 cs 0 [] (z ∷ []) motive
    (keyed right b ∷ keyed left base ∷ []) (z ∷ []) value
  exact : call use ≡ ready (App (App (App (App (App (var 0)
    (ren suc motive)) (ren suc base)) (ren suc use)) (var 4)) (ren suc value))
  exact = refl
  -- The child itself has type D z z. Only its recursive result has type N.
  child : call (branch (App (var 1) (var 5))) ≡ invalid
  child = refl
