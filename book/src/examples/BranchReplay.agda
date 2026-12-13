{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module BranchReplay where

open import Agda.Builtin.Maybe using (nothing)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Unit using (⊤; tt)
open import FunctionTerms
open import FunctionConversion using (U; Both; both; Empty)
open import FunctionTyping using (Context; nil; param; local; _⊢_∶_; Assigns; variable′; skipP)
open import LocalDefinitions using (asRenaming; unfold; pastVar)
open import FunctionBinders using (Header; bind; result; module AnonymousArrow)
open AnonymousArrow using (arrow)
open import FunctionChecking using (module ReplayEvidence)
open ReplayEvidence using (checked)
open import FunctionNormalization using (module WithBudget)
open import RecordFieldComparison using (Attempt; done; pending; invalid; andThen; decision)
open import ConstructorBranches using (module Branch; outside; rigid)
import FamilyConstructors as C

Success : ∀ {A : Set} → Attempt A → Set
Success (done _) = ⊤
Success invalid = Empty
Success pending = Empty

extract : ∀ {A : Set} (r : Attempt A) → Success r → A
extract (done x) _ = x
extract invalid ()
extract pending ()

shift : Sub
shift i = var (suc (suc i))

-- Put the recursor and handler in scope after the field telescope.
shift-two : ∀ {Γ A B} → Assigns Γ (param (param Γ A) B) shift
Assigns.typed shift-two {A = A} p
  rewrite asRenaming (λ i → suc (suc i)) A | sym (renRen suc suc (λ i → suc (suc i)) (λ _ → refl) A) =
  variable′ (skipP (skipP p))
Assigns.equations shift-two {v = v} p
  rewrite asRenaming (λ i → suc (suc i)) v | sym (renRen suc suc (λ i → suc (suc i)) (λ _ → refl) v) =
  unfold (pastVar (pastVar p))

module Shape (ctx : Context) (p : Nat) (indices ctor : Header) (j : Nat) where
  open Branch ctx p indices ctor j
  inputs-ok : rigid (suc p) ctx ≡ true → Attempt Bool
  inputs-ok ok = andThen (prepare 0 ok) λ _ → done true

  methodType : Nat → Attempt Term
  methodType k = andThen (check k) λ m → done (Method.type m)

-- The fields are left : T, tag : N, right : T. The motive lives at level one.
module Tree where
  base = param (param nil (U 0)) (U 0)
  tree = bind (var 0) (bind (var 2) (bind (var 2) (result (var 3))))
  open Branch base 0 (result (U 0)) tree 1

  triple : Term → Term → Term → Term → Term
  triple c x i y = App (App (App c x) i) y

  -- In Δ the bindings are right, tag, left, M, K, T, N (newest first).
  root = triple (var 4) (var 2) (var 1) (var 0)
  ih : Nat → Term
  ih i = App (var 3) (var i)
  schema : Term → Term
  schema conclusion =
    Pi (var 2) (Pi (var 4) (Pi (var 4)
      (arrow (ih 2) (arrow (ih 0) (App (var 3) conclusion)))))

  built : Method
  built = extract (check 0) tt

  method-type : Method.type built ≡ schema root
  method-type = refl

  -- Bind first the recursor, then the branch, above the original fields.
  module Test (m : Method) where
    open Method m
    θ = param (param Δ R) (ren suc (sub (outside h var) type))
    expected = target shift
    recurse = at-parent shift (var 1)
    branch = right shift (var 1) (var 0)

  open Test built
  family-value = triple (var 6) (var 4) (var 3) (var 2)
  branch-call : Nat → Nat → Term
  branch-call i j = App (App (triple (var 0) (var 4) (var 3) (var 2))
                            (App (var 1) (var i))) (App (var 1) (var j))

  at-parent : expected ≡ App (var 5) family-value
  at-parent = refl
  before : recurse ≡ App (var 1) family-value
  before = refl
  after : branch ≡ branch-call 4 2
  after = refl

  test : Context → Term → Term → Attempt Bool
  test ctx A t = andThen (decision (WithBudget.replay 0 ctx A t)) λ _ → done true

  left-checks : test θ expected recurse ≡ done true
  left-checks = refl
  right-checks : test θ expected branch ≡ done true
  right-checks = refl
  swapped : test θ expected (branch-call 2 4) ≡ invalid
  swapped = refl
  wrong-parent : test θ (App (var 5) (var 4)) branch ≡ invalid
  wrong-parent = refl

module Equality where
  -- The two parameters are A and x. The constructor has no fields and returns Eq A x x.
  family = Pi (U 0) (Pi (var 0) (Pi (var 1) (U 0)))
  base = param (param (param nil family) (U 0)) (var 0)
  ix = bind (var 1) (result (U 0))
  ctor = result (Tree.triple (var 2) (var 1) (var 0) (var 0))
  module E = Shape base 2 ix ctor 0
  reflexivity : E.methodType 0 ≡ done (App (App (var 0) (var 2)) (var 1))
  reflexivity = refl

module Vector where
  -- Base, newest first: A, Vec, S, N.
  ns = param (param nil (U 0)) (Pi (var 0) (var 1))
  base = param (param ns (Pi (U 0) (Pi (var 2) (U 0)))) (U 0)
  ix = bind (var 3) (result (U 0))
  at : Nat → Nat → Term → Term
  at v a k = App (App (var v) (var a)) k
  ctor = bind (var 3) (bind (var 1) (bind (at 3 2 (var 1))
           (result (at 4 3 (App (var 5) (var 2))))))
  module V = Shape base 1 ix ctor 0
  -- tail, x, k, M, Cons, A, Vec, S, N.
  child = App (App (var 3) (var 2)) (var 0)
  goal = App (App (var 3) (App (var 7) (var 2))) (Tree.triple (var 4) (var 2) (var 1) (var 0))
  method = Pi (var 5) (Pi (var 3) (Pi (at 5 4 (var 1)) (arrow child goal)))
  cons : V.methodType 0 ≡ done method
  cons = refl

  module B = Branch base 1 ix ctor 0
  built : B.Method
  built = extract (B.check 0) tt
  module Applied (m : B.Method) where
    open B.Method m
    θ = param (param B.Δ B.R) (ren suc (sub (outside B.h var) type))
    lhs = at-parent shift (var 1)
    rhs = right shift (var 1) (var 0)
    result-type = target shift
    step-check : Attempt (Both (θ ⊢ lhs ∶ result-type) (θ ⊢ rhs ∶ result-type))
    step-check =
      andThen (decision (WithBudget.replay 0 θ (sub shift B.R) (var 1))) λ { (checked g _ r) →
      andThen (decision (WithBudget.replay 0 θ (sub (outside B.h shift) type) (var 0))) λ { (checked _ _ b) →
      done (step {Θ = θ} {σ = shift} {r = var 1} {b = var 0} shift-two g r b) } }

  open Applied built
  cons-value = Tree.triple (var 6) (var 4) (var 3) (var 2)
  next = App (var 9) (var 4)
  recursive-result = App (App (var 1) (var 4)) (var 2)
  before : lhs ≡ App (App (var 1) next) cons-value
  before = refl
  after : rhs ≡ App (Tree.triple (var 0) (var 4) (var 3) (var 2)) recursive-result
  after = refl
  conclusion : result-type ≡ App (App (var 5) next) cons-value
  conclusion = refl

  supplied : andThen step-check (λ _ → done true) ≡ done true
  supplied = refl

module Callback where
  open C.RecordedParameters using (tagScope; step; at)
  ix = bind (var 3) (result (U 0))
  module D = Shape tagScope 1 ix (step 1) 0
  -- children, M, Step, tag, D, z, N. The callback binds k.
  child = App (var 1) (var 0)
  ih = Pi (var 6) (App (App (var 2) (var 0)) child)
  goal = App (App (var 1) (var 5)) (App (var 2) (var 0))
  method-type : D.methodType 0 ≡ done (Pi (Pi (var 5) (at 4 3 0)) (arrow ih goal))
  method-type = refl

  module B = Branch tagScope 1 ix (step 1) 0
  built : B.Method
  built = extract (B.check 0) tt
  -- Bind the recursor and branch above children, then enter the callback.
  under-k : B.Method.right built shift (var 1) (var 0) ≡
            App (App (var 0) (var 2))
              (Lam (var 8) (App (App (var 4) (var 0)) (App (var 3) (var 0)))
                (App (App (var 2) (var 0)) (App (var 3) (var 0))))
  under-k = refl

  module Changed = Shape tagScope 1 ix (step 0) 0
  child-forms : Changed.inputs-ok refl ≡ done true
  child-forms = refl
  changed-child : Changed.methodType 0 ≡ invalid
  changed-child = refl
  module Wrong = Shape tagScope 1 ix (result (at 1 2 2)) 0
  parent-forms : Wrong.inputs-ok refl ≡ done true
  parent-forms = refl
  changed-parent : Wrong.methodType 0 ≡ invalid
  changed-parent = refl
  module Short = Shape tagScope 1 ix (result (App (var 1) (var 0))) 0
  partial-is-not-a-type : Short.inputs-ok refl ≡ invalid
  partial-is-not-a-type = refl
  missing-argument : C.Occurrences.atSelf 2 1 0 (App (var 1) (var 0)) ≡ nothing
  missing-argument = refl

module Endpoints where
  alias = local nil (U 1) (U 0)
  module Rigid = Shape (param alias (U 0)) 0 (result (U 0)) (result (var 0)) 0
  outer-definition : Rigid.methodType 0 ≡ done (App (var 0) (var 1))
  outer-definition = refl
  module Defined = Shape alias 0 (result (U 1)) (result (var 0)) 0
  defined-self : Defined.methodType 0 ≡ invalid
  defined-self = refl

  module Extra = Shape Tree.base 0 (result (U 0)) (result (Pi (var 1) (var 1))) 0
  extra-forms : Extra.inputs-ok refl ≡ done true
  extra-forms = refl
  function-result : Extra.methodType 0 ≡ invalid
  function-result = refl
  module Other = Shape Tree.base 0 (result (U 0)) (result (var 1)) 0
  other-forms : Other.inputs-ok refl ≡ done true
  other-forms = refl
  unrelated-result : Other.methodType 0 ≡ invalid
  unrelated-result = refl
  module Delayed = Shape Tree.base 0 (result (U 0))
                    (result (App (Lam (U 0) (U 0) (var 0)) (var 0))) 0
  unfinished : Delayed.methodType 0 ≡ pending
  unfinished = refl
  exposed : Delayed.methodType 1 ≡ done (App (var 0) (var 1))
  exposed = refl

-- A closed assignment to the abstract function context. The recursor and branch
-- are ordinary functions here, so type agreement alone cannot imply an equation.
module Closed where
  open import InterfaceSubstitution using (images; module Verify)
  open import FunctionTyping using (nil✓)
  open import FunctionNormalization using (bounded; complete; exhausted; compareAnswers)
  open import FunctionChecking using (yes; no)

  choice = Pi (U 0) (Pi (var 0) (Pi (var 1) (var 2)))
  choose : Nat → Term
  choose i = Lam (U 0) (Pi (var 0) (Pi (var 1) (var 2)))
             (Lam (var 0) (Pi (var 1) (var 2)) (Lam (var 1) (var 2) (var i)))

  signature-at : Nat → Term
  signature-at zero = choice
  signature-at (suc n) = Pi choice (signature-at n)

  select : Nat → Nat → Term
  select zero i = var i
  select (suc n) i = Lam choice (signature-at n) (select n i)

  base = param (param nil (U 1)) (U 1)
  open Branch base 0 (result (U 1)) Tree.tree 1
  -- right, tag, left, M, K, T, N.
  values = choose 0 ∷ choose 0 ∷ choose 1 ∷ Lam choice (U 1) choice ∷
           select 3 2 ∷ choice ∷ choice ∷ []
  σ = images values
  rec = select 1 0

  compare : ∀ {A B x y} → nil ⊢ x ∶ A → nil ⊢ y ∶ B → Attempt Bool
  compare p q with bounded 12 nil✓ p | bounded 12 nil✓ q
  ... | exhausted _ | _ = pending
  ... | complete _ | exhausted _ = pending
  ... | complete x | complete y with compareAnswers x y
  ...   | yes _ = done true
  ...   | no _ = done false

  run : Term → Attempt Bool
  run handler =
    andThen (check 0) λ m →
    let open Method m
    in andThen (Verify.check 12 nil✓ scope values) λ a →
       andThen (decision (WithBudget.replay 12 nil (sub σ R) rec)) λ { (checked _ _ r) →
       andThen (decision (WithBudget.replay 12 nil (sub (outside h σ) type) handler)) λ { (checked _ _ b) →
       case-step (step a nil✓ r b) } }
    where
      case-step : ∀ {A x y} → Both (nil ⊢ x ∶ A) (nil ⊢ y ∶ A) → Attempt Bool
      case-step (both x y) = compare x y

  follows-left : run (select 5 1) ≡ done true
  follows-left = refl

  takes-right : run (select 5 0) ≡ done false
  takes-right = refl

module Families where
  open import FamilyBranches using (module Replay)
  open C using (ready; unfinished)
  open C.RecordedParameters using (h; step; at; coreFields)
  open C.Signal using (inputs)
  open import ConstructorExport using (module Transfer)

  small = result (U 0)
  large = result (U 1)
  tip = result (var 0)
  empty : Replay.branch-types 0 nil small 0 [] 0 ≡ ready []
  empty = refl

  -- A field storing a small type requires level one, regardless of motive level.
  stores = bind (U 0) (result (var 1))
  above-family : Replay.branch-types 0 nil small 0 (tip ∷ stores ∷ []) 1 ≡ C.invalid
  above-family = refl

  tip-type = App (var 0) (var 1)
  stores-type = Pi (U 0) (App (var 1) (App (var 2) (var 0)))
  lower-motive : Replay.branch-types 0 nil large 0 (tip ∷ stores ∷ []) 0 ≡ ready (tip-type ∷ stores-type ∷ [])
  lower-motive = refl
  higher-motive : Replay.branch-types 0 nil large 0 (stores ∷ tip ∷ []) 2 ≡ ready (stores-type ∷ tip-type ∷ [])
  higher-motive = refl

  -- Removing self from the domain is necessary even when the whole type forms.
  negative = bind (Pi (var 0) (var 2)) (result (var 1))
  negative-domain : Replay.branch-types 0 (param nil (U 0)) small 0 (negative ∷ []) 0 ≡ C.invalid
  negative-domain = refl

  delayed = result (App (Lam (U 0) (U 0) (var 0)) (var 0))
  alias = local nil (U 1) (U 0)
  delayed-works : Replay.branch-types 1 alias small 0 (delayed ∷ []) 0 ≡ ready (tip-type ∷ [])
  delayed-works = refl
  stops-first : Replay.branch-types 0 alias small 0 (delayed ∷ stores ∷ []) 0 ≡ unfinished
  stops-first = refl
  then-rejects : Replay.branch-types 1 alias small 0 (delayed ∷ stores ∷ []) 0 ≡ C.invalid
  then-rejects = refl

  eq = bind (U 0) (bind (var 0) (bind (var 1) small))
  reflexivity : Replay.branch-types 0 nil eq 2 (Equality.ctor ∷ []) 0 ≡
                ready (App (App (var 0) (var 2)) (var 1) ∷ [])
  reflexivity = refl

  callback : Replay.branch-types 0 inputs h 1 (step 1 ∷ []) 0 ≡
             ready (Pi (Pi (var 5) (at 4 3 0)) (arrow Callback.ih Callback.goal) ∷ [])
  callback = refl
  changed-tag : Replay.branch-types 0 inputs h 1 (step 0 ∷ []) 0 ≡ C.invalid
  changed-tag = refl
  changed-result : Replay.branch-types 0 inputs h 1 (result (at 1 2 0) ∷ []) 0 ≡ C.invalid
  changed-result = refl

  -- adapt, payload, k, M, K, mark, tag, Transfer, F, T.
  open Transfer using (surroundings; header; fiber)
  value = Tree.triple (var 4) (var 2) (var 1) (var 0)
  target = Tree.triple (var 3) (var 2) (var 1) value
  method = Pi (var 6) (Pi (fiber 6 0) (Pi (arrow (fiber 7 5) (fiber 7 1)) target))
  two-indices : Replay.branch-types 0 surroundings header 2 (coreFields ∷ []) 0 ≡ ready (method ∷ [])
  two-indices = refl

module SameSignature where
  open import FamilyBranches using (module Replay)
  open Families using (small; tip)
  open C using (ready; _>>=_)
  open import FunctionTyping using (Formed)

  -- Newest first: R, L, T. Both constructors have type T.
  module Two = Replay 0 nil small 0 (tip ∷ tip ∷ []) 0
  constructors = param (param (param nil (U 0)) (var 0)) (var 1)
  motive = Pi (var 2) (U 0)
  arm : Nat → Term
  arm i = App (var 0) (var i)
  result-type = Pi (var 3) (App (var 1) (var 0))
  expected = Pi motive (arrow (arm 2) (arrow (arm 1) result-type))

  -- Either order forms a type. Only one associates each branch with its constructor.
  swapped = Pi motive (arrow (arm 1) (arrow (arm 2) result-type))
  swapped-forms : Tree.test constructors (U 1) swapped ≡ done true
  swapped-forms = refl
  separated : Tree.test (param constructors swapped) (ren suc expected) (var 0) ≡ invalid
  separated = refl

  exact : Two.signature-type ≡ ready expected
  exact = refl

  context-ok : (Two.check >>= λ a → ready (Two.Checked.context a)) ≡ ready constructors
  context-ok = refl
  level : (Two.check >>= λ a → ready (Formed.level (Two.Checked.formed a))) ≡ ready 1
  level = refl

  repeated = Pi motive (arrow (arm 1) (arrow (arm 1) result-type))
  repeated-forms : Tree.test constructors (U 1) repeated ≡ done true
  repeated-forms = refl
  distinct : Tree.test (param constructors repeated) (ren suc expected) (var 0) ≡ invalid
  distinct = refl

  -- With three nullary constructors, the first one has two later binders.
  three = Pi (Pi (var 3) (U 1)) (arrow (arm 3) (arrow (arm 2)
            (arrow (arm 1) (Pi (var 4) (App (var 1) (var 0))))))
  all-three : Replay.signature-type 0 nil small 0 (tip ∷ tip ∷ tip ∷ []) 1 ≡ ready three
  all-three = refl

module Eliminators where
  open import FamilyBranches using (module Replay)
  open C using (ready; unfinished)
  open C.ResultSort using (small; h)

  -- The family result unfolds Small. With no constructors the motive still matters.
  empty = Pi (Pi (App (var 1) (var 0)) (U 1)) (Pi (App (var 2) (var 1)) (App (var 1) (var 0)))
  header-only : C.replayCore 1 small h 1 [] ≡ ready (C.family 1 [])
  header-only = refl
  one-step : Replay.signature-type 1 small h 1 [] 1 ≡ unfinished
  one-step = refl
  no-arms : Replay.signature-type 2 small h 1 [] 1 ≡ ready empty
  no-arms = refl

  wrong-family : Replay.signature-type 0 (param nil (U 0)) (result (U 0)) 0
                  (result (var 1) ∷ []) 0 ≡ C.invalid
  wrong-family = refl

  module Cons where
    open Vector using (ns; ctor; method; at)
    header = bind (U 0) (bind (var 2) (result (U 0)))
    -- Before binding M: Cons, A, Vec, S, N.
    motive = Pi (var 4) (Pi (at 3 2 (var 0)) (U 0))
    rec = Pi (var 5) (Pi (at 4 3 (var 0)) (App (App (var 2) (var 1)) (var 0)))
    exact : Replay.signature-type 0 ns header 1 (ctor ∷ []) 0 ≡ ready (Pi motive (arrow method rec))
    exact = refl

    -- Exercise the explicit split in isolation. Source inference on [] keeps both binders.
    no-constructors = Pi (Pi (var 3) (Pi (at 2 1 (var 0)) (U 0)))
                         (Pi (var 4) (Pi (at 3 2 (var 0)) (App (App (var 2) (var 1)) (var 0))))
    empty-indexed : Replay.signature-type 0 ns header 1 [] 0 ≡ ready no-constructors
    empty-indexed = refl

  module Order where
    open C.RecordedParameters using (step; stepType; at) renaming (h to header)
    open C.Signal using (inputs)
    tip = bind (var 3) (result (at 2 1 0))
    tipType = Pi (var 2) (Pi (var 3) (at 2 1 0))
    forward = tip ∷ step 1 ∷ []
    reverse = step 1 ∷ tip ∷ []

    exports : C.replayCore 0 inputs header 1 forward ≡ ready (C.family 1 (tipType ∷ stepType ∷ []))
    exports = refl
    reversed : C.replayCore 0 inputs header 1 reverse ≡ ready (C.family 1 (stepType ∷ tipType ∷ []))
    reversed = refl

    -- Under M, the constructor slots are 2 then 1 in either order.
    motive = Pi (var 5) (Pi (at 4 3 0) (U 0))
    rec = Pi (var 6) (Pi (at 5 4 0) (at 2 1 0))
    tip-arm : Nat → Term
    tip-arm i = Pi (var 6) (App (App (var 1) (var 0)) (App (var (suc i)) (var 0)))
    step-arm : Nat → Term
    step-arm i =
      let ih = Pi (var 7) (App (App (var 2) (var 0)) Callback.child)
          goal = App (App (var 1) (var 6)) (App (var (suc i)) (var 0))
      in Pi (Pi (var 6) (at 5 4 0)) (arrow ih goal)
    methods : Replay.signature-type 0 inputs header 1 forward 0 ≡
              ready (Pi motive (arrow (tip-arm 2) (arrow (step-arm 1) rec)))
    methods = refl
    exchanged : Replay.signature-type 0 inputs header 1 reverse 0 ≡
                ready (Pi motive (arrow (step-arm 2) (arrow (tip-arm 1) rec)))
    exchanged = refl
