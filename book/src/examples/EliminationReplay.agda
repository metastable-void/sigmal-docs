{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module EliminationReplay where

open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import FunctionTerms
open import FunctionBinders using (bind; result)
open import FunctionTyping using (nil; param; local)
open import LocalDefinitions using (assume)
open import FunctionConversion using (U)
open import FunctionNormalization using (natEq)
open import ClosedSymbols using (natural; bytes) renaming (local to site)
open import FamilyConstructors using (Result; ready; invalid; unavailable; unfinished; _>>=_)
open import KeyedElimination using (module Using)
open import ConstructorStep using (expose; module Exposed)
open ConstructorStep.Using natEq using (module Run)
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

  step : ∀ v bs → Result (Maybe Term)
  step v bs = Run.run 0 nil kind 0 lr 0 locals [] (var 2) [] v bs
  first-arm : step (var 4) reversed ≡ ready (just (var 2))
  first-arm = refl
  second-arm : step (var 3) arms ≡ ready (just (var 1))
  second-arm = refl
  moved-declaration : Run.run 0 nil kind 0 rl 0 new-locals [] (var 2) [] (var 3) arms
                      ≡ ready (just (var 2))
  moved-declaration = refl

  hidden = Let (var 5) (var 4) (var 0)
  behind-let : Run.run 1 nil kind 0 lr 0 locals [] (var 2) [] hidden arms ≡ ready (just (var 2))
  behind-let = refl
  cannot-expose : step hidden arms ≡ unfinished
  cannot-expose = refl

  -- The outer identity must unfold under all six newer bindings before two beta steps.
  identity = local nil (Pi (U 0) (Pi (var 0) (var 1)))
    (Lam (U 0) (Pi (var 0) (var 1)) (Lam (var 0) (var 1) (var 0)))
  via-id : Nat → Result (Maybe Term)
  via-id k = Run.run k identity kind 0 lr 0 locals [] (var 2) []
    (App (App (var 6) (var 5)) (var 4)) reversed
  short : via-id 2 ≡ unfinished
  short = refl
  through-id : via-id 3 ≡ ready (just (var 2))
  through-id = refl

  -- A neutral function stays at the head even if its argument would expose L.
  stuck = App (var 0) (ren suc hidden)
  no-work : ∀ Γ x → (expose 0 (assume Γ) (App (var 0) x) >>= λ e → ready (Exposed.value e))
                     ≡ ready (App (var 0) x)
  no-work Γ x = refl
  with-f = Pi (var 2) (U 0) ∷ App (var 0) (var 2) ∷ App (var 1) (var 2) ∷
           Pi (var 5) (var 6) ∷ []
  under-f : Nat → Result (Maybe Term)
  under-f k = Run.run k nil kind 0 lr 0 with-f [] (var 3) [] stuck
    (keyed left (var 2) ∷ keyed right (var 1) ∷ [])
  type-comparison : under-f 0 ≡ unfinished
  type-comparison = refl
  neutral-call : under-f 1 ≡ ready nothing
  neutral-call = refl

  delayed = Let (App (var 2) (var 3)) (var 0) (var 0)
  delayed-arms = keyed left (var 1) ∷ keyed right delayed ∷ []
  checked-first : call delayed-arms ≡ ready (App (App (App (App (var 0) (var 3)) (var 2))
                                             (ren suc delayed)) (var 5))
  checked-first = refl
  during-step : step (var 4) delayed-arms ≡ unfinished
  during-step = refl
  with-budget : Run.run 1 nil kind 0 lr 0 locals [] (var 2) [] (var 4) delayed-arms ≡ ready (just (var 2))
  with-budget = refl

  wrong = keyed left (var 1) ∷ keyed right (var 1) ∷ []
  skipped : call wrong ≡ invalid
  skipped = refl
  check-before-step : step (var 4) wrong ≡ invalid
  check-before-step = refl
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

  -- Both results inhabit T. Selecting the other branch would still type-check.
  fixed-step : ∀ k v → Result (Maybe Term)
  fixed-step k v = Run.run k alias kind 0 lr 0 [] [] constantM [] v reversed
  left-value : fixed-step 4 (var 1) ≡ ready (just (var 2))
  left-value = refl
  right-value : fixed-step 4 (var 0) ≡ ready (just (var 1))
  right-value = refl
  -- A newer binding t : T has the same type as the two constructors.
  local-value : Run.run 4 nil kind 0 lr 0 (var 2 ∷ []) [] (ren suc constantM) [] (var 0)
    (keyed right (var 1) ∷ keyed left (var 2) ∷ []) ≡ ready nothing
  local-value = refl
  stopped : fixed-step 0 (var 1) ≡ unfinished
  stopped = refl

  duplicate-key : Replay.prepare 0 nil kind 0 (keyed left tip ∷ keyed left tip ∷ []) 0 ≡ invalid
  duplicate-key = refl
  duplicate-different : Replay.prepare 0 nil kind 0
    (keyed left tip ∷ keyed left (bind (var 0) (result (var 1))) ∷ []) 0 ≡ invalid
  duplicate-different = refl

module Cycle where
  cs = keyed left tip ∷ keyed right tip ∷ keyed other tip ∷ []
  -- In the client, newest first: C, B, A, T. Supply B ↦ C, C ↦ A, A ↦ B.
  motive = Lam (var 3) (U 0) (var 4)
  arms = keyed right (var 0) ∷ keyed other (var 2) ∷ keyed left (var 1) ∷ []
  select : Term → Result (Maybe Term)
  select v = Run.run 4 nil kind 0 cs 0 [] [] motive [] v arms
  a : select (var 2) ≡ ready (just (var 2))
  a = refl
  b : select (var 1) ≡ ready (just (var 1))
  b = refl
  c : select (var 0) ≡ ready (just (var 3))
  c = refl
  duplicate : Run.run 4 nil kind 0 cs 0 [] [] motive [] (var 0) (keyed left (var 0) ∷ arms) ≡ invalid
  duplicate = refl
  family-head : select (var 3) ≡ invalid
  family-head = refl
  unbound : select (var 4) ≡ invalid
  unbound = refl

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

  -- Each spelling of x can differ from the one supplied to the eliminator.
  alias = Let (var 2) (var 1) (var 0)
  eliminate : ∀ t i → Result (Maybe Term)
  eliminate t i = Run.run 8 nil h 2 cs 0 locals ps motive (i ∷ [])
    (App (App (var 3) (var 2)) t) (keyed left (var 1) ∷ [])
  convertible : eliminate alias alias ≡ ready (just (var 2))
  convertible = refl
  beta = App (Lam (var 2) (var 3) (var 0)) (var 1)
  via-beta : eliminate beta (var 1) ≡ ready (just (var 2))
  via-beta = refl
  wrong-parameter : eliminate (var 0) (var 0) ≡ invalid
  wrong-parameter = refl
  wrong-result : eliminate (var 1) (var 0) ≡ invalid
  wrong-result = refl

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
  neutral : Run.run 2 nil h 1 [] 0 locals (var 1 ∷ []) motive [] (var 0) [] ≡ ready nothing
  neutral = refl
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

  -- The recursive hypothesis calls the same eliminator at x, on Tip z x.
  rec = App (App (App (var 0) (ren suc motive)) (ren suc base)) (ren suc use)
  tips = App (var 2) (var 4)
  at-x : Term → Term
  at-x f = App (App (ren suc f) (var 0)) (App (ren suc tips) (var 0))
  hypothesis = Lam (var 5) (at-x (ren suc motive)) (at-x rec)
  callback : Run.run 8 Signal.inputs h 1 cs 0 [] (z ∷ []) motive (z ∷ []) value
    (keyed right use ∷ keyed left base ∷ []) ≡ ready (just (App (App (ren suc use) tips) hypothesis))
  callback = refl

module Predecessor where
  open import ClosedSymbols using (text)
  open import SequenceLiterals using (scalar; yes)
  open import FunctionConversion using (Seq; inside; here; contractApp; _then_; stop)
  open import LocalDefinitions using (dropRaised)

  -- The structural number type in predecessor-proof.sigmal, in key order.
  nextKey zeroKey : Key
  nextKey = text (scalar 78 yes ∷ scalar 101 yes ∷ scalar 120 yes ∷ scalar 116 yes ∷ [])
  zeroKey = text (scalar 90 yes ∷ scalar 101 yes ∷ scalar 114 yes ∷ scalar 111 yes ∷ [])
  cs = keyed nextKey (bind (var 0) (result (var 1))) ∷ keyed zeroKey tip ∷ []

  -- Zero, Next and N occupy slots 0, 1 and 2. The branch binds k before the answer.
  motive = Lam (var 2) (U 0) (var 3)
  branch = Lam (var 2) (Pi (var 3) (var 4)) (Lam (var 3) (var 4) (var 1))
  call : Term → Term → Result (Maybe Term)
  call v arm = Run.run 6 nil kind 0 cs 0 [] [] motive [] v
    (keyed nextKey arm ∷ keyed zeroKey (var 0) ∷ [])

  at-zero : call (var 0) branch ≡ ready (just (var 1))
  at-zero = refl
  one = App (var 1) (var 0)
  rec = App (App (App (var 0) (ren suc motive)) (ren suc branch)) (var 1)
  at-one : call one branch ≡ ready (just (App (App (ren suc branch) (var 1)) (App rec (var 1))))
  at-one = refl
  missing-answer : call one (Lam (var 2) (var 3) (var 0)) ≡ invalid
  missing-answer = refl

  returns-child : ∀ k ih → Seq (App (App (ren suc branch) k) ih) k
  returns-child k ih = inside (here contractApp) then contractApp then finish
    where
      finish : Seq ((ren suc k) [ ih ]) k
      finish rewrite dropRaised ih k = stop

module Direct where
  open import FamilyConstructors using (module Signal)
  -- Tip k : D k, Node k (d : D k) : D z. The child index need not be z.
  family = App (var 1) (var 0)
  cs = keyed left (bind (var 2) (result family)) ∷
       keyed right (bind (var 2) (bind family (result (App (var 2) (var 3))))) ∷ []
  -- In the client, newest first: y, Node, Tip, D, z, N.
  at-k = App (var 4) (var 0)
  motive = Lam (var 5) (Pi at-k (U 0)) (Lam at-k (U 0) (var 7))
  base = Lam (var 5) (var 6) (var 0)
  tail = Pi (var 7) (var 8)
  use = Lam (var 5) (Pi at-k tail) (Lam at-k tail (Lam (var 7) (var 8) (var 0)))
  child = App (var 2) (var 0)
  value = App (App (var 1) (var 0)) child
  rec = App (App (App (var 0) (ren suc motive)) (ren suc base)) (ren suc use)
  supply : Term → Term
  supply f = App (App f (var 1)) (ren suc child)

  child-index : Run.run 8 Signal.inputs Signal.h 0 cs 0 (var 4 ∷ []) [] motive (var 4 ∷ []) value
    (keyed left base ∷ keyed right use ∷ []) ≡ ready (just (App (supply (ren suc use)) (supply rec)))
  child-index = refl

module TwoFields where
  -- Pair A has a constructor taking two values of A.
  h = bind (U 0) kind
  pair = bind (var 0) (bind (var 1) (result (App (var 3) (var 2))))
  cs = keyed left pair ∷ []
  -- Under Pair and its constructor, add A : U 0, x : A, y : A.
  locals = U 0 ∷ var 0 ∷ var 1 ∷ []
  motive = Lam (App (var 4) (var 2)) (U 0) (var 3)
  branch = Lam (var 2) (Pi (var 3) (var 4)) (Lam (var 3) (var 4) (var 1))
  apply : Term → Result (Maybe Term)
  apply v = Run.run 4 nil h 1 cs 0 locals (var 2 ∷ []) motive [] v (keyed left branch ∷ [])
  partial = App (App (var 3) (var 2)) (var 1)
  full = App partial (var 0)
  ordered : apply full ≡ ready (just (App (App (ren suc branch) (var 2)) (var 1)))
  ordered = refl
  too-few : apply partial ≡ invalid
  too-few = refl
  too-many : apply (App full (var 0)) ≡ invalid
  too-many = refl

  -- Expose the constructor in function position without normalizing the first field.
  alias = Let (var 2) (var 1) (var 0)
  first-field = App (App (var 3) (var 2)) alias
  hidden = Let (Pi (var 2) (App (var 5) (var 3))) first-field (var 0)
  unchanged : apply (App hidden (var 0)) ≡
              ready (just (App (App (ren suc branch) (ren suc alias)) (var 1)))
  unchanged = refl
