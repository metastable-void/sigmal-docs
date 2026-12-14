{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module WrapperConversion where

open import Agda.Builtin.Bool using (true)
open import RawTerms true
open import RawConversion true using (U)
open import RawTyping true using (env; param)
open import RawEquality true using (Judgment; Decide; yes; termEq)
open import NestedApplications using (In; compose; reverse)
open import RawChecking true using (module Using)
open import NestedChecking using (module Requests; byKey)
open import RecordDecisions using (module Rules)
open import NestedTyping using (_⊢_∶_; atLevel; Formed; convert; unique)
open import NestedTransport using (argument; substitute)
open import WrapperBudget using (Check; test; decide; immediate; sequence; prepared; compared)
open import RecordConversion using (Limit)
open import RecordImports using (Import; plan; assignment)
open import TargetEmbedding using (embed)
open import WrapperStep using (module At; small; large)
open import WrapperProjection using (module Instance; module Simple; module Dependent)
open Using.ReplayEvidence In byKey using (Interface)
open Interface using (resultType; resultTerm; contextOK)
open Formed using (formation)
open Requests using (Plan; prove; require)

-- One instance of the constructor step, closed under the syntax of a body.
-- The depth counts binders crossed since the checked caller context.
module Rewrite (call branch : Term) where
  depth : Scope → Nat → Nat
  depth outer n = n
  depth inner n = suc n

  mutual
    data Changes : Nat → Term → Term → Set where
      root : Changes 0 call branch
      shift : ∀ {n a b} → Changes n a b → Changes (suc n) (ren suc a) (ren suc b)
      variable′ : ∀ {n i} → Changes n (var i) (var i)
      inside : ∀ {n f xs ys} → Children n xs ys → Changes n (node f xs) (node f ys)

    data Children (n : Nat) : ∀ {ds} → Fields ds → Fields ds → Set where
      done : Children n end end
      more : ∀ {d ds a b} {xs ys : Fields ds} → Changes (depth d n) a b → Children n xs ys →
             Children n (_▹_ {d} a xs) (b ▹ ys)

  Related : Nat → Sub → Sub → Set
  Related n σ τ = ∀ i → Changes n (σ i) (τ i)

  lift : ∀ {n σ τ} d → Related n σ τ → Related (depth d n) (liftS d σ) (liftS d τ)
  lift outer p i = p i
  lift inner p zero = variable′
  lift inner p (suc i) = shift (p i)

  mutual
    term : ∀ {n σ τ} → Related n σ τ → ∀ t → Changes n (sub σ t) (sub τ t)
    term p (var i) = p i
    term p (node f ts) = inside (fields p ts)

    fields : ∀ {n σ τ ds} → Related n σ τ → (ts : Fields ds) →
             Children n (subFields σ ts) (subFields τ ts)
    fields p end = done
    fields p (_▹_ {d} t ts) = more (term (lift d p) t) (fields p ts)

  plug : ∀ t → Changes 0 (t [ call ]) (t [ branch ])
  plug = term (λ { zero → root ; (suc _) → variable′ })

module Through {i} (step : At.Checked i) (R r : Term) where
  open Instance step R r hiding (inputs)

  -- The same substitution installs the caller and the selected branch.
  record Frame (B t : Term) : Set where
    constructor frame
    field
      left : Import source (var 2) (embed W.lhs) target args row
      right : Interface source (var 2) (embed W.rhs)
      body : Interface (param target row) B t

    valid = Import.target left
    l = argument valid (Import.requested left)
    σ′ = assignment (contextOK right) valid (Import.inputs left)
    installed : target ⊢ branch ∶ row
    installed = substitute σ′ (resultTerm right)
    h = argument valid installed

    original : target ⊢ t [ call ] ∶ B [ call ]
    original = substitute l (resultTerm body)
    reduced : target ⊢ t [ branch ] ∶ B [ branch ]
    reduced = substitute h (resultTerm body)
    originalType : Formed target (B [ call ])
    originalType = atLevel _ (substitute l (formation (resultType body)))
    reducedType : Formed target (B [ branch ])
    reducedType = atLevel _ (substitute h (formation (resultType body)))

  record Inputs (B t T u : Term) : Set where
    constructor given
    field
      start : Frame B t
      answer : Interface target T u
    open Frame start public

  -- The only change to the body and its type is the receiver step.
  record Trace (e B t T u : Term) : Set where
    constructor via
    field
      subject : e ≡ t [ call ]
      inputs : Inputs B t T u
      types : In (env target) (B [ branch ]) T
      values : In (env target) (t [ branch ]) u

  open Inputs
  open Trace
  open Rewrite call branch

  -- Both paths use the one installed step. The tail comparisons are types and values.
  module Replay {e B t T u} (p : Trace e B t T u) where
    initial : target ⊢ e ∶ B [ call ]
    initial rewrite subject p = original (inputs p)

    changeType : Changes 0 (B [ call ]) (B [ branch ])
    changeType = plug B

    changeTerm : Changes 0 e (t [ branch ])
    changeTerm rewrite subject p = plug t

    atRequest : target ⊢ t [ branch ] ∶ T
    atRequest = convert (reduced (inputs p)) (formation (resultType (answer (inputs p)))) (types p)

  install : ∀ {B t} → Plan (Interface (param target row) B t) → Plan (Frame B t)
  install checkBody =
    require (plan source (var 2) (embed W.lhs) target args row) Frame.left λ l′ →
    require (Rules.replay source (var 2) (embed W.rhs)) Frame.right λ h′ →
    require checkBody Frame.body λ b → prove (frame l′ h′ b)

  prepare : ∀ B t T u → Plan (Inputs B t T u)
  prepare B t T u =
    require (install (Rules.replay (param target row) B t)) start λ f →
    require (Rules.replayIn (Frame.valid f) T u) answer λ v →
    prove (given f v)

  replayTrace : ∀ e B t T u → Check (Trace e B t T u)
  replayTrace e B t T u =
    sequence (immediate (termEq e (t [ call ]))) subject λ original′ →
    sequence (prepared (prepare B t T u)) inputs λ a →
    let g = valid a
        b = formation (resultType (answer a))
    in sequence (compared g (formation (reducedType a)) b) types λ eq →
       sequence (compared g (convert (reduced a) b eq) (resultTerm (answer a))) values λ ok →
       immediate (yes (via original′ a eq ok))

  check : Nat → ∀ e B t T u → Judgment Limit (Trace e B t T u)
  check k e B t T u = test (replayTrace e B t T u) k

  decideTrace : ∀ e B t T u → Decide (Trace e B t T u)
  decideTrace e B t T u = decide (replayTrace e B t T u)

  -- For one body and receiver, the answer cannot depend on the supplied annotations.
  sameResult : ∀ {e B C t T V u v} → Trace e B t T u → Trace e C t V v → In (env target) u v
  sameResult p q = compose (reverse (values p)) (values q)

  sameType : ∀ {e B C t T V u v} → Trace e B t T u → Trace e C t V v → In (env target) T V
  sameType p q = unique (valid (inputs p)) (Replay.atRequest p) (Replay.atRequest q)

open import RecordReplay using (Verdict; outcome; replay; accepted; rejected; pending)

module Fixed where
  open Simple using (R; r; read)
  open Instance small R r using (call; A; x)
  open Through small R r using (check)

  readField : outcome (check 4 (read call) (ren suc A) (read (var 0)) A x) ≡ accepted
  readField = refl

module Test where
  open Dependent using (R; r; carrier; item)
  module D = Through large R r
  open Instance large R r using (target; row; call; branch; A; x; y)
  B = carrier (var 0)
  t = item (var 0)

  rightValue : outcome (D.check 4 (item call) B t A x) ≡ accepted
  rightValue = refl

  wrongValue : outcome (D.check 4 (item call) B t A y) ≡ rejected
  wrongValue = refl

  changedBody : outcome (D.check 4 (item call) (ren suc A) (ren suc x) A x) ≡ rejected
  changedBody = refl

  guessedType : outcome (D.check 4 (item call) (ren suc A) t A x) ≡ rejected
  guessedType = refl

  -- The requested term must match before unfolding any let.
  throughLet : outcome (D.check 4 (Let row call t) B t A x) ≡ rejected
  throughLet = refl

  limitedSteps : outcome (D.check 1 (item call) B t A x) ≡ pending
  limitedSteps = refl

  result : Term → Term
  result C = Pi C (ren suc C)

  choose : Term → Term
  choose z = Lam (carrier z) (ren suc (carrier z)) (ren suc (item z))

  returnsOuter = Lam A (ren suc A) (ren suc x)
  identity = Lam A (ren suc A) (var 0)

  changedType : outcome (D.check 4 (item call) B t (result A) identity) ≡ rejected
  changedType = refl

  -- Switching x to y at the same row changes the caller term.
  swapped = Rec on (10 ∷ 20 ∷ []) R (var 2 ▹ var 0 ▹ end)
  module Swap = Through large R swapped

  changedInput : outcome (Swap.check 4 (item call) B t A y) ≡ rejected
  changedInput = refl

  -- Reading the carrier alone would hide an ill-typed item.
  bad = Rec on (10 ∷ 20 ∷ []) R (result (var 2) ▹ var 1 ▹ end)
  module Invalid = Through large R bad
  module I = Instance large R bad
  badInput : outcome (Invalid.check 4 (carrier I.call) (U 0) B (U 0) (result A)) ≡ rejected
  badInput = refl

  -- The two projections in the annotations and one in the body need six steps.
  under : Nat → Term → Verdict
  under k u = outcome (D.check k (choose call) (result B) (choose (var 0)) (result A) u)

  fiveSteps : under 5 returnsOuter ≡ pending
  fiveSteps = refl

  underBinder : under 6 returnsOuter ≡ accepted
  underBinder = refl

  captured : under 6 identity ≡ rejected
  captured = refl

  before : replay 5 target (result (carrier call)) (choose call) ≡ accepted
  before = refl

  after : replay 5 target (result A) (choose branch) ≡ accepted
  after = refl
