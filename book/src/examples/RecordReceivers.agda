{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordReceivers where

open import FunctionTerms
open import FunctionConversion using (U; equal; variableHead)
open import NeutralConversion using (lastArgument)
open import FunctionTyping
open import LocalDefinitions using (In; localPi; reverse; instances; raw; unfold; substIn; asRenaming; pastVar)
import FunctionBinders as H
open H using (Header; result; bodyType)
open import FunctionChildren using (call-typed)
open import RecordChildren using (Selectors; scope; enter; declare)
open Selectors
open import FunctionChecking using (yes; no)
open import FunctionNormalization using (natEq; module WithBudget)
open import RecordFieldComparison using (Telescope; end; bind; done; invalid; pending)
open import RecordLiteralChecking using (module Variable; Layout; Checked; at-projection-type)
open Variable using (opened; past; select; Access; access)
open Access

-- Use the selector declarations for recursive children with no leading arguments.
fields : ∀ {Γ} → Telescope Γ → Header
fields end = result (U 0)
fields (bind _ {A} _ tail) = H.bind A (fields tail)

level : ∀ {Γ} → Telescope Γ → Nat
level end = 0
level (bind _ (atLevel i _) tail) = maxN i (level tail)

up : Sub
up i = var (suc i)

weaken : ∀ {Γ A} → Assigns Γ (param Γ A) up
Assigns.typed weaken {A = B} p rewrite asRenaming suc B = variable′ (skipP p)
Assigns.equations weaken {v = v} p rewrite asRenaming suc v = unfold (pastVar p)

compose : ∀ {Γ Δ Θ σ τ} → Assigns Γ Δ σ → Assigns Δ Θ τ → Assigns Γ Θ (λ i → sub τ (σ i))
Assigns.typed (compose {σ = σ} {τ} m n) {A = A} p
  rewrite sym (subSub τ σ (λ i → sub τ (σ i)) (λ _ → refl) A) =
  substitute n (Assigns.typed m p)
Assigns.equations (compose {σ = σ} {τ} m n) {v = v} p
  rewrite sym (subSub τ σ (λ i → sub τ (σ i)) (λ _ → refl) v) =
  substIn τ (Assigns.equations n) (Assigns.equations m p)

-- Insert a selector outside the receiver binder.
older = liftS inner up
fresh = App (var 1) (var 0)

shift : ∀ B → sub older B ≡ ren (liftR inner suc) B
shift B = sym (subRen var (liftR inner suc) older (λ { zero → refl ; (suc _) → refl }) B) ∙
          subId var (λ _ → refl) (ren (liftR inner suc) B)

project : ∀ {Δ} R B → param (param Δ (Pi R B)) (sub up R) ⊢ fresh ∶ sub older B
project R B rewrite asRenaming suc R | shift B = call-typed (variable′ hereP)

data Sound (Γ : Context) (ℓ : Nat) : Selectors → Set where
  ok : ∀ {Δ R σ} → Valid Δ → Δ ⊢ R ∶ U ℓ → Assigns Γ (param Δ R) σ →
       Sound Γ ℓ (scope Δ (result R) σ)

extend : ∀ {Γ ℓ s} (T : Telescope Γ) → Sound Γ ℓ s → Sound (opened T) ℓ (declare (fields T) s)
extend end p = p
extend (bind _ {A} (atLevel _ a) tail) (ok {R = R} {σ} g r m) =
  extend tail (ok (param✓ g (product r (substitute m a))) (substitute weaken r)
    (assignParam (compose m (underP R weaken)) current))
  where
    current : param (param _ (Pi R (sub σ A))) (sub up R) ⊢ fresh ∶ sub (λ i → sub older (σ i)) A
    current rewrite sym (subSub older σ (λ i → sub older (σ i)) (λ _ → refl) A) = project R (sub σ A)

selectors : ∀ {Γ} → Telescope Γ → Selectors
selectors {Γ} T = declare (fields T) (enter (param Γ (U (level T))) (result (var 0)) up)

sound : ∀ {Γ} (T : Telescope Γ) → Valid Γ → Sound (opened T) (level T) (selectors T)
sound T g = extend T (ok (param✓ g (universe′ _)) (variable′ hereP) (compose weaken weaken))

-- Later selectors shift older ones by one. None shifts the receiver.
get : Nat → Term
get i = App (var (suc i)) (var 0)

keeps : ∀ {Γ Δ R σ} (T : Telescope Γ) i → σ i ≡ get i →
        prior (declare (fields T) (scope Δ (result R) σ)) (past T i) ≡ get (past T i)
keeps end i p = p
keeps (bind _ _ tail) i p = keeps tail (suc i) (cong (sub older) p)

selected : ∀ {Γ Δ R σ} (T : Telescope Γ) k {p : Access k T} → select k T ≡ done p →
           prior (declare (fields T) (scope Δ (result R) σ)) (index p) ≡ get (index p)
selected end k ()
selected (bind j _ tail) k e with natEq k j
... | yes refl with e
...   | refl = keeps tail 0 refl
selected (bind j _ tail) k e | no _ with select k tail in q | e
... | invalid | ()
... | pending | ()
... | done (access i A v f) | refl = selected tail k q

assignment : ∀ {Γ ℓ s} → Sound Γ ℓ s → Assigns Γ (param (context s) (bodyType (args s))) (prior s)
assignment (ok _ _ m) = m

module Use {Γ} (T : Telescope Γ) (g : Valid Γ) where
  s = selectors T
  Δ = context s
  R = bodyType (args s)

  images : Sub → Term → Sub
  images τ d i = sub (consSub d τ) (prior s i)

  supply : ∀ {Ξ τ d} → Assigns Δ Ξ τ → Ξ ⊢ d ∶ sub τ R → Assigns (opened T) Ξ (images τ d)
  supply m d = compose (assignment (sound T g)) (assignParam m d)

  -- The lookup used for a literal chooses the same selector on a whole receiver.
  projection : ∀ {Ξ τ d k} {p : Access k T} → select k T ≡ done p →
               Assigns Δ Ξ τ → Ξ ⊢ d ∶ sub τ R →
               Ξ ⊢ App (τ (index p)) d ∶ sub (images τ d) (type p)
  projection {k = k} {p} eq m v with Assigns.typed (supply m v) (binding p)
  ... | q rewrite selected {Δ = param Γ (U (level T))} {var 0} {λ i → var (suc (suc i))} T k eq = q

  congruent : ∀ {E τ d e} → In E d e → ∀ t →
              In E (sub (images τ d) t) (sub (images τ e) t)
  congruent {τ = τ} {d} {e} p t = instances (images τ d) (images τ e) t λ i →
    instances (consSub d τ) (consSub e τ) (prior s i) λ { zero → p ; (suc _) → raw equal }

  -- A realization must supply the equations for its own receiver.
  at-literal : ∀ {Ξ τ d σ xs t A} {l : Layout T xs} →
               Assigns Δ Ξ τ → Ξ ⊢ d ∶ sub τ R → Assigns Γ Ξ σ → Checked Ξ σ T l →
               (∀ i → In (env Ξ) (images τ d i) (Variable.fill σ l i)) →
               opened T ⊢ t ∶ A → Ξ ⊢ sub (Variable.fill σ l) t ∶ sub (images τ d) A
  at-literal m v n full agree client =
    at-projection-type (typeFormed (Variable.valid T g) client) (supply m v)
      (λ i → reverse (agree i)) (Variable.specialize n full client)

module Example where
  open import RecordFieldComparison using (labelled; module Using)
  open import RecordLiteralChecking using (entry; empty; first; skip; checked; finished)
  open import FunctionNormalization using (Outcome; outcome; accepted; rejected; unfinished)
  open import BranchReplay using (extract)
  open import Agda.Builtin.Unit using (tt)

  row = labelled 10 (U 0) ∷ labelled 20 (var 0) ∷ []
  T = extract (Using.check (WithBudget.service 0) nil✓ [] row) tt
  open Use T nil✓

  -- R, A, default, f : R → R, d : R, e : R.
  client = param (param (param Δ (Pi R (ren suc R))) (var 3)) (var 4)
  f = var 2
  d = var 1
  e = var 0
  A = var 4
  value = var 3
  identity = Lam (var 5) (var 6) (var 0)

  -- In this context the type selector is opaque. Its argument is recoverable.
  requires : ∀ {x y} → client ⊢ y ∶ var 5 → client ⊢ App value y ∶ App A x → In (env client) y x
  requires typed result′ = lastArgument (variableHead 4) (variableHead 4)
    (unique (apply′ (variable′ (skipP (skipP (skipP hereP)))) typed) result′)

  suffices : ∀ {x y} → client ⊢ x ∶ var 5 → client ⊢ y ∶ var 5 → In (env client) y x →
             client ⊢ App value y ∶ App A x
  suffices tx ty eq = convert (apply′ (variable′ (skipP (skipP (skipP hereP)))) ty)
    (apply′ (variable′ (skipP (skipP (skipP (skipP hereP))))) tx) (appEq (raw equal) eq)

  check : Nat → Term → Term → Outcome
  check k x y = outcome (WithBudget.replay k client (App A x) (App value y))

  forward : check 0 (App f d) (App f d) ≡ accepted
  forward = refl

  wrong-input : check 0 (App f e) (App f d) ≡ rejected
  wrong-input = refl

  wrong-receiver : check 0 d (App f d) ≡ rejected
  wrong-receiver = refl

  needs-beta : check 0 d (App identity d) ≡ unfinished
  needs-beta = refl

  after-beta : check 1 d (App identity d) ≡ accepted
  after-beta = refl

  -- One realization uses X : U 0 as the receiver and X → X as its carrier.
  carrier = Lam (U 0) (U 0) smallIdentityType
  carrier-type : ∀ {Ξ} → Ξ ⊢ carrier ∶ Pi (U 0) (U 0)
  carrier-type = lambda (universe′ 0) (universe′ 0)
    (product (variable′ hereP) (variable′ (skipP hereP)))

  τ = consSub poly (consSub carrier (consSub (U 0) up))
  model : Assigns Δ oneType τ
  model = assignParam (assignParam (assignParam weaken (universe′ 0)) carrier-type)
    (convert polyChecked (product (universe′ 0) (apply′ carrier-type (variable′ hereP)))
      (localPi (raw equal) (reverse (asEquation betaR))))

  selected-default : oneType ⊢ App poly (var 0) ∶ App carrier (var 0)
  selected-default = projection {k = 20} refl model (variable′ hereP)

  -- The literal writes default before A.
  idX = Lam (var 0) (var 1) (var 0)
  entries = labelled 20 idX ∷ labelled 10 smallIdentityType ∷ []
  layout : Layout T entries
  layout = entry (skip first) (entry first empty)

  full : Checked oneType up T layout
  full = checked (product (variable′ hereP) (variable′ (skipP hereP))) (checked specialized finished)

  computes : ∀ i → In (env oneType) (images τ (var 0) i) (Variable.fill up layout i)
  computes zero = asEquation betaR
  computes (suc zero) = asEquation betaR
  computes (suc (suc _)) = raw equal

  realized : ∀ {t B} → opened T ⊢ t ∶ B →
             oneType ⊢ sub (Variable.fill up layout) t ∶ sub (images τ (var 0)) B
  realized = at-literal model (variable′ hereP) weaken full computes
