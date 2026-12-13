{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordConsistency where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (_,_)
open import RawTerms true
open import RawConversion true using (U; both; Steps; One; Empty; inside; here; later; stop)
open import RawTyping true using (env; param; hereP; skipP) renaming (nil to closed)
open import RecordConversion using (Normal; run; answer; exhausted; Limit)
open import RecordReduction using (variable-only)
open import RecordHeads using (shape)
open import NestedApplications using (In; compose; reverse)
open import NestedConversion using (productParts)
open import NestedTyping hiding (productParts)
open import NestedTransport using (moveEq; weakerP; renameTyped)
open import NestedReduction using (body; checked)
open import NestedPreservation using (many)
open import NestedHeads using (forced)
open import NestedBudget using (Halts)
open import NestedChecking using (module Run; module Persistence; module ReplayEvidence)
open import RecordReplay using (outcome; rejected)
open import RawChecking true using (Judgment; yes; no)
open import ReplayBudget using (Eventually; mapAt)
open ReplayEvidence using (checked)
open Persistence using (Settled; proved; refuted)
open import InitializerBudget using (termBudget; restrict)
open import ClosedRecords

-- A lambda's domain annotation need only convert to the requested universe.
parameter : ∀ {A i} → In (env closed) A (U i) → TypeVariables (param closed A)
parameter {A} {i} p hereP = i , moveEq {closed} {param closed A} {suc} {A} {U i} weakerP p

every : Nat → Term
every i = Pi (U i) (var 0)

noNormal : ∀ {i t} → closed ⊢ t ∶ every i → Normal One t → Empty
noNormal {i} p n with atHead refl (closedForm p n)
... | function {A} with body p
...   | checked a b t with productParts (unique nil✓ (lambda a b t) p)
...     | both dom cod with classify (param✓ nil✓ a) (parameter {A} {i} dom) t
  (λ step → n (inside (later (later (here step)))))
...       | canonical h eq _ with forced {x = var 0} stop (λ q → cong shape (variable-only q)) h
  (compose (reverse cod) eq)
...         | ()

noNormalReduct : ∀ {i t u} → closed ⊢ t ∶ every i → Steps t u → Normal One u → Empty
noNormalReduct p steps = noNormal (many nil✓ p steps)

-- A purported inhabitant would exhaust every allowance.
never : ∀ {i t} → closed ⊢ t ∶ every i → ∀ b → run b t ≡ exhausted
never {t = t} p b with run b t
... | exhausted = refl
... | answer _ steps normal with noNormalReduct p steps normal
...   | ()

consistency : Halts → ∀ {i t} → closed ⊢ t ∶ every i → Empty
consistency h p with termBudget (restrict h) nil✓ p
... | b , ready = ready (never p b)

-- Applying a polymorphic fixed-point operator to identity would
-- choose an element of each type, even without a fixed-point equation.
fixType : Nat → Term
fixType i = Pi (U i) (Pi (Pi (var 0) (var 1)) (var 1))

noFix : Halts → ∀ {i f} → closed ⊢ f ∶ fixType i → Empty
noFix h {i} p = consistency h {i}
  (lambda (universe′ i) (variable′ hereP) (apply′ (apply′ (renameTyped weakerP p) (variable′ hereP))
    (lambda (variable′ hereP) (variable′ (skipP hereP)) (variable′ hereP))))

-- Exhaustion of the checker and exhaustion of the term reducer are
-- different observations. A rejection requires a completed check.
verdict : ∀ {P} → (P → Empty) → (j : Judgment Limit P) → Settled j → outcome j ≡ rejected
verdict impossible (yes p) proved = absurd (impossible p)
verdict impossible (no _) refuted = refl

rejects : Halts → ∀ {T} → (∀ {u} → closed ⊢ u ∶ T → Empty) →
          ∀ t → Eventually (λ k → outcome (Run.replay k closed T t) ≡ rejected)
rejects h {T} impossible t = mapAt (NestedBudget.replay h closed T t)
  (λ k → verdict (λ { (checked _ _ p) → impossible p }) (Run.replay k closed T t))

rejectsFix : Halts → ∀ i t → Eventually (λ k → outcome (Run.replay k closed (fixType i) t) ≡ rejected)
rejectsFix h i = rejects h {fixType i} (noFix h {i})

module Test where
  open import Agda.Builtin.Sigma using (fst)
  open import RawConversion true using (projectβ; first; none; stayFields; _then_)
  open import NestedReplay using (replay)
  open import RecordBudget using (Ready)
  open InitializerBudget using (initializer)
  open Example using (evidence)

  -- The type parameter itself inhabits its universe.
  wrong : replay 0 closed (every 0) (Lam (U 0) (var 0) (var 0)) ≡ rejected
  wrong = refl

  R = RNil on
  empty = Rec on [] R end
  box = RCons on 0 R (RNil on)
  entries : Fields (slots (0 ∷ []))
  entries = empty ▹ end
  read = Get on 0 (Rec on (0 ∷ []) box entries)
  module Checked = Run.Interface 0 (evidence (Run.replay 0 closed R read))

  projected : Canonical closed RecordHeads.recordType empty
  projected = atHead refl (normalResult Checked.resultTerm
    (projectβ (first refl none) (stayFields entries) then stop)
    (λ { (inside (here (inside ()))) ; (inside (later ())) }))

  testType = Let R read (U 0)
  short : run 1 testType ≡ exhausted
  short = refl
  enough : Ready (run 2 testType)
  enough ()
  extracted : fst (initializer 2 R read enough) ≡ 1
  extracted = refl
