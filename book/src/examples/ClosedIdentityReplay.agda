{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ClosedIdentityReplay where

open import FunctionTerms
open import FunctionConversion using (U; Both; both; Neutral; applied; equal; _⇒_; zeta; stay; atom)
open import FunctionTyping using (Context; nil; param; local; env; _⊢_∶_; Formed; unique; convert; appEq)
open import LocalDefinitions using (In; raw; expand; expanded; fromExpanded)
open import NeutralConversion using (decompose; argument)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import ConstructorExport using (constructorType; raiseBy)
import FamilyConstructors as Families
open import FunctionBinders using (Header; bind; result; signature; abstraction; module AnonymousArrow)
open import FunctionNormalization using (Outcome; outcome; accepted; rejected; unfinished; module WithBudget)

atEndpoints : Term → Term → Term → Term → Term
atEndpoints family carrier left right = App (App (App family carrier) left) right

-- Keep the resolved family head and carrier fixed. A witness with a known
-- diagonal type can check at other endpoints precisely when both convert.
module Endpoints {Γ : Context} {family carrier x witness : Term}
                 (diagonal : Γ ⊢ witness ∶ atEndpoints family carrier x x) where
  necessary : ∀ {l r} → Neutral (sub (expand (env Γ)) family) →
              Γ ⊢ witness ∶ atEndpoints family carrier l r →
              Both (In (env Γ) x l) (In (env Γ) x r)
  necessary rigid checked with decompose (applied (applied (applied rigid)))
                                         (applied (applied (applied rigid)))
                                         (expanded (unique diagonal checked))
  ... | argument (argument _ left) right = both (fromExpanded left) (fromExpanded right)

  sufficient : ∀ {l r} → Formed Γ (atEndpoints family carrier l r) →
               In (env Γ) x l → In (env Γ) x r →
               Γ ⊢ witness ∶ atEndpoints family carrier l r
  sufficient target left right =
    convert diagonal (Formed.formation target) (appEq (appEq (raw equal) left) right)

module UnitReplay where
  -- Each signature is in the scope of the preceding declarations.
  unaryHeader = result (U 0)
  unary = param nil (signature unaryHeader)
  data UnaryOrder : Set where zeroFirst nextFirst : UnaryOrder

  orderedPair : ∀ {A : Set} → UnaryOrder → A → A → List A
  orderedPair zeroFirst z n = z ∷ n ∷ []
  orderedPair nextFirst z n = n ∷ z ∷ []

  zeroHeader = result (var 0)
  nextHeader = bind (var 0) (result (var 1))
  unaryConstructors : UnaryOrder → Families.Result Families.Callables
  unaryConstructors order = Families.derive 0 nil unaryHeader (orderedPair order zeroHeader nextHeader)
  unary-signatures : unaryConstructors zeroFirst ≡ Families.ready (Families.family 0 (var 0 ∷ Pi (var 0) (var 1) ∷ []))
  unary-signatures = refl
  withZero = param unary (var 0)
  withNext = param withZero (AnonymousArrow.arrow (var 1) (var 1))

  sameHeader = bind (U 0) (bind (var 0) (bind (var 1) (result (U 0))))
  family-kind : outcome (WithBudget.replay 0 withNext (U 1) (signature sameHeader)) ≡ accepted
  family-kind = refl
  too-small : outcome (WithBudget.replay 0 withNext (U 0) (signature sameHeader)) ≡ rejected
  too-small = refl

  withSame = param withNext (signature sameHeader)
  -- Source signature under A, x, y. Only A and x are parameters.
  sourceResult = atEndpoints (var 3) (var 2) (var 1) (var 1)
  constructorResult = atEndpoints (var 2) (var 1) (var 0) (var 0)
  derived = Families.derive 0 withNext sameHeader (result sourceResult ∷ [])
  reflHeader = bind (U 0) (bind (var 0) (result constructorResult))
  derived-signature : derived ≡ Families.ready (Families.family 2 (signature reflHeader ∷ []))
  derived-signature = refl
  families = param withSame (signature reflHeader)

  identityHeader = bind (U 0) (bind (var 0) (result (var 1)))
  identityType = signature identityHeader
  identityBody = abstraction identityHeader (var 0)

  -- Under the identity binder: identity, Refl, Same, Next, Zero, Unary.
  carrier = var 5
  z = var 4
  nextZ = App (var 3) z
  idZ = App (App (var 0) carrier) z
  claim = atEndpoints (var 2) carrier
  witness = App (App (var 1) carrier) z

  -- Both source definitions remain in the returned term. The checked result
  -- type is stated outside the identity and proof binders.
  unit : Term → Term
  unit annotation = Let identityType identityBody (Let annotation witness (var 0))
  -- Outside both lets, Refl and Same occupy slots 0 and 1.
  zeroRef nextRef : UnaryOrder → Term
  zeroRef zeroFirst = var 3
  zeroRef nextFirst = var 2
  nextRef zeroFirst = var 2
  nextRef nextFirst = var 3

  claimAt : Term → Term
  claimAt x = atEndpoints (var 1) (var 4) x x
  exported = claimAt (zeroRef zeroFirst)

  -- Contracting both lets on raw syntax erases even an invalid annotation.
  erase-lets : ∀ annotation → unit annotation ⇒ App (App (var 0) (var 4)) (var 3)
  erase-lets annotation = zeta (stay identityBody) (zeta (stay witness) atom)

  check : Nat → Term → Outcome
  check fuel annotation = outcome (WithBudget.replay fuel families exported (unit annotation))

  insufficient : check 0 (claim idZ z) ≡ unfinished
  insufficient = refl

  replaySame : Nat → Term → Term → Context → Families.Result Families.Callables → Maybe Outcome
  replaySame fuel expected body deps (Families.ready (Families.family _ (ctorType ∷ []))) =
    just (outcome (WithBudget.replay fuel (param (param deps (signature sameHeader)) ctorType)
                                   expected body))
  replaySame _ _ _ _ _ = nothing

  -- Both Unary constructor types were derived in the context of Unary.
  -- Weaken the second type under the first constructor's binding.
  replayUnit : Nat → Term → Term → Families.Result Families.Callables → Maybe Outcome
  replayUnit fuel expected body (Families.ready (Families.family _ (firstType ∷ secondType ∷ []))) =
    replaySame fuel expected body deps (Families.derive 0 deps sameHeader (result sourceResult ∷ []))
    where deps = param (param unary firstType) (ren suc secondType)
  replayUnit _ _ _ _ = nothing

  source-result : replayUnit 3 exported (unit (claim idZ z)) (unaryConstructors zeroFirst) ≡ just accepted
  source-result = refl

  -- The source fixture fixes two structural declarations, including the keys.
  -- The body's source-level names may vary. The consumer fixes its claim here.
  open import Agda.Builtin.String using (String; primStringEquality)

  open import FamilyComparison using (module Declarations)
  module Heads = Declarations String
  open Heads public using (keyed)

  data Declaration : Set where
    familyItem : Heads.Declaration → Declaration
    define : Term → Term → Declaration

  pattern decl h cs = familyItem (Heads.decl h cs)
  pattern coreDecl h n cs = familyItem (Heads.coreDecl h n cs)

  KeyedConstructor = Declarations.Named String Header

  expectedDeclarations : UnaryOrder → List Declaration
  expectedDeclarations order =
    decl unaryHeader (orderedPair order (keyed "Zero" zeroHeader) (keyed "Next" nextHeader)) ∷
    decl sameHeader (keyed "Refl" (result sourceResult) ∷ []) ∷ []

  -- Here the roles and constructor scopes have already been recorded.
  -- Refl's result sees x, A, and Same, with no binder for the index y.
  coreDeclarations : UnaryOrder → List Declaration
  coreDeclarations order =
    coreDecl unaryHeader 0 (orderedPair order (keyed "Zero" zeroHeader) (keyed "Next" nextHeader)) ∷
    coreDecl sameHeader 2 (keyed "Refl" (result constructorResult) ∷ []) ∷ []

  stale-constructor-scope : Families.replayCore 0 withNext sameHeader 2 (result sourceResult ∷ []) ≡ Families.invalid
  stale-constructor-scope = refl

  record Reading : Set where
    pattern
    constructor reading
    field
      declarations : List Declaration
      body : Term

  -- Each entry checks in the context left by its predecessors.
  module SourceKeys = Declarations.Using String primStringEquality
  module Tables where
    open Families using (Result; ready; _>>=_)

    data Installed : Set where
      installed : List Nat → Context → Installed

    -- A local definition adds one slot and no parameter count.
    derive : Nat → Context → List Declaration → Result Installed
    derive _ Γ [] = ready (installed [] Γ)
    derive fuel Γ (define A v ∷ ds) with outcome (WithBudget.replay fuel Γ A v)
    ... | accepted = derive fuel (local Γ A v) ds
    ... | rejected = Families.invalid
    ... | unfinished = Families.unfinished
    derive fuel Γ (familyItem d ∷ ds) = SourceKeys.prepare fuel Γ d >>= λ where
      (Heads.checked h n cs) →
        derive fuel (SourceKeys.bindConstructors (param Γ (signature h)) cs) ds >>= λ where
          (installed ps Δ) → ready (installed (n ∷ ps) Δ)

  contextAfter : Nat → Context → List Declaration → Families.Result Context
  contextAfter fuel Γ ds = Tables.derive fuel Γ ds Families.>>= λ where
    (Tables.installed _ Δ) → Families.ready Δ

  -- Outside the source bindings, nearest first: unit constructor, family, brand, Sym.
  profileUnit : Nat → Term
  profileUnit n = raiseBy n (App (var 0) (var 2))

  unitDeclaration : Declaration
  unitDeclaration = coreDecl (bind (var 1) (result (U 0))) 1
    (keyed "unit" (result (App (var 1) (var 0))) ∷ [])

  checkIn : Context → Nat → Reading → Term → Families.Result Outcome
  checkIn Γ fuel (reading ds body) expected = contextAfter fuel Γ ds Families.>>= λ Δ →
    Families.ready (outcome (WithBudget.replay fuel Δ expected body))

  checkReadingAt : Nat → Reading → Term → Families.Result Outcome
  checkReadingAt = checkIn nil

  -- Assume the profile's Sym and brand, then check the nominal declaration itself.
  unitProfile : Nat → Families.Result Context
  unitProfile b = contextAfter b (param (param nil (U 0)) (var 0)) (unitDeclaration ∷ [])

  checkWithUnitAt : Reading → Term → Families.Result Outcome
  checkWithUnitAt input expected = unitProfile 1 Families.>>= λ Γ → checkIn Γ 1 input expected

  replayReading : (order : UnaryOrder) → Nat → (input : Reading) →
                  Reading.declarations input ≡ expectedDeclarations order → Maybe Outcome
  replayReading order fuel (reading .(expectedDeclarations order) body) refl =
    replayUnit fuel (claimAt (zeroRef order)) body (unaryConstructors order)

  changed-right : check 3 (claim idZ nextZ) ≡ rejected
  changed-right = refl

  changed-left : check 3 (claim nextZ z) ≡ rejected
  changed-left = refl

  opaqueContext = param families identityType

  opaque-application : outcome (WithBudget.replay 3 opaqueContext (claim idZ z) witness) ≡ rejected
  opaque-application = refl

  opaque-control : outcome (WithBudget.replay 0 opaqueContext (claim z z) witness) ≡ accepted
  opaque-control = refl

  -- With a supplied proof, the two abstract points can remain distinct
  -- variables in the context. Trying Refl at the left point still fails.
  points = param (param families (var 4)) (var 5)
  atPoints = atEndpoints (var 3) (var 6) (var 1) (var 0)
  assumed-proof : outcome (WithBudget.replay 0 (param points atPoints)
                           (ren suc atPoints) (var 0)) ≡ accepted
  assumed-proof = refl

  reflexivity-at-left : outcome (WithBudget.replay 0 points atPoints
                         (App (App (var 2) (var 6)) (var 1))) ≡ rejected
  reflexivity-at-left = refl

  -- With the original split fixed, y is unavailable. Reinferring from this
  -- different source declaration instead retains all three header binders.
  refers-to-y : constructorType 2 sameHeader (result (atEndpoints (var 3) (var 2) (var 1) (var 0))) ≡ nothing
  refers-to-y = refl

  allThree = result (atEndpoints (var 3) (var 2) (var 1) (var 0))
  forwarded = signature (bind (U 0) (bind (var 0) (bind (var 1) allThree)))
  changed-declaration : Families.derive 0 withNext sameHeader (allThree ∷ []) ≡
                        Families.ready (Families.family 3 (forwarded ∷ []))
  changed-declaration = refl

  -- The candidate has the right arity and always produces Same Unary Zero Zero.
  -- In the result the nearest names are x, A, Same, Next, Zero, Unary.
  frozenHeader = bind (U 0) (bind (var 0) (result (atEndpoints (var 2) (var 5) (var 4) (var 4))))
  frozen = param withSame (signature frozenHeader)
  closed-control : outcome (WithBudget.replay 3 frozen exported (unit (claim idZ z))) ≡ accepted
  closed-control = refl

  check-supplied-signature : outcome (WithBudget.replay 0 families
                              (ren suc (signature frozenHeader)) (var 0)) ≡ rejected
  check-supplied-signature = refl

  viaLet = Let (U 1) (ren suc (signature reflHeader)) (var 0)
  equivalent-signature : outcome (WithBudget.replay 1 families viaLet (var 0)) ≡ accepted
  equivalent-signature = refl

  module Open (dependencies : Context) where
    firstHeader = bind (U 0) (bind (var 0) (bind (var 1) (result (var 2))))
    withFirst = local dependencies (signature firstHeader) (abstraction firstHeader (var 1))

    -- Under the two binders of keep: m, n, first, Refl, Same, Next, Zero, Unary.
    run : Term → Term → Term → Term → Outcome
    run a b endPoint atPoint = outcome (WithBudget.replay 4 withFirst
        (signature header) (abstraction header proof))
      where
        selected = App (App (App (var 2) (var 7)) a) b
        header = bind (var 5) (bind (var 6) (result (atEndpoints (var 4) (var 7) selected endPoint)))
        proof = App (App (var 3) (var 7)) atPoint

  n = var 1
  m = var 0

  first-of-two : Open.run families n m n n ≡ accepted
  first-of-two = refl
  other-endpoint : Open.run families n m m n ≡ rejected
  other-endpoint = refl
  other-witness : Open.run families n m n m ≡ rejected
  other-witness = refl
  swapped-inputs : Open.run families m n n n ≡ rejected
  swapped-inputs = refl
  coincident-arguments : Open.run families n n n n ≡ accepted
  coincident-arguments = refl
  fixed-at-zero : Open.run frozen n m n n ≡ rejected
  fixed-at-zero = refl
