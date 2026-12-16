{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordSource where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (_+_; _==_)
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawTerms true public hiding (end; _▹_)
import RawTerms true as Raw
open import RawTyping true using (Context; local; param)
open import RawChecking true using (yes; no; incomplete)
open import NestedChecking using (module Run)
open import RecordHeads using (sort; recordType)
import NestedHeads as Heads
open import NestedTyping using (Valid; local✓; module Formed)
open import NestedReduction using (validType)
open import NestedReplay using (replay)
open import RecordReplay using (Verdict)
open import FamilyConstructors using (Result; ready; invalid; unavailable; unfinished; _>>=_)
open import ClosedIdentityReplay using (module UnitReplay)
open import FunctionEmbedding using (context)
import FunctionTyping as F

open import FunctionBinders using (module Syntax)
open Syntax true public

-- Source terms keep their original indices. A lookup from an earlier
-- initializer can use only those indices available at the point of use.
Partial = Nat → Result Term

here : Partial
here i = ready (var i)

push : Result Term → Partial → Partial
push v σ zero = v
push v σ (suc i) = σ i

lift : Scope → Partial → Partial
lift outer σ = σ
lift inner σ = push (ready (var 0)) (λ i → σ i >>= λ t → ready (ren suc t))

mutual
  instantiate : Partial → Term → Result Term
  instantiate σ (var i) = σ i
  instantiate σ (node f ts) = arguments σ ts >>= λ us → ready (node f us)

  arguments : ∀ {ds} → Partial → Fields ds → Result (Fields ds)
  arguments σ Raw.end = ready Raw.end
  arguments σ (Raw._▹_ {d} t ts) =
    instantiate (lift d σ) t >>= λ u → arguments σ ts >>= λ us → ready (u Raw.▹ us)

-- Only expressions can be read from an earlier initializer. Unit-level
-- bindings always run in the context of their preceding declarations.
Body = Nat → Context → Result Term
Nested = ∀ {Γ} → Partial → Nat → Valid Γ → Maybe Term → Result Term

-- A call can supply its next domain once the function and all
-- arguments to its left are available in the current scope.
nextDomain : ∀ {Γ} → Nat → Valid Γ → Term → Result Term
nextDomain b g f with Run.functionOf b g (Run.infer b g f)
... | no _ = invalid
... | incomplete _ = unfinished
... | yes (A , _ , _) = ready A

-- Keep the application structure until the argument domains are known.
-- The body of a lambda and the fields of a literal have their own scope.
data Expression : Set where
  atom : Term → Expression
  call : Expression → Expression → Expression
  projected : Nat → Expression → Expression
  emptyCall : Expression → Expression
  supplied : Expression → Nested → Expression
  scoped : (Partial → Body) → Expression

finish : Term → Expression
finish (App f a) = call (finish f) (finish a)
finish (Get on k r) = projected k (finish r)
finish t = atom t

-- A prefix can include &{} because the argument has exactly two
-- readings, both closed. Use the same choice at the written call.
data EmptyForm : Set where
  asType asValue : EmptyForm

blank : EmptyForm → Term
blank asType = RNil on
blank asValue = Rec on [] (RNil on) Raw.end

emptyAt : ∀ {Γ} → Nat → Valid Γ → Term → Result EmptyForm
emptyAt b g A with Run.formationOf b g (Run.infer b g A)
... | no _ = invalid
... | incomplete _ = unfinished
... | yes a with Heads.expose b g a sort
...   | incomplete _ = unfinished
...   | yes _ = ready asType
...   | no _ = ready asValue

-- Track only what a bare name can tell us in an argument position.
data Mark : Set where
  target emptyRef unmarked : Mark

Aliases = Nat → Mark

data Mode : Set where
  prefix : Aliases → Mode
  elaborate : Mode

namedEmpty : Mode → Expression → Bool
namedEmpty (prefix names) (atom (var j)) with names j
... | emptyRef = true
... | _ = false
namedEmpty _ _ = false

emptyArgument : ∀ {Γ} → Nat → Valid Γ → Term → Result EmptyForm
emptyArgument b g f = nextDomain b g f >>= emptyAt b g

-- More reductions cannot bring a missing argument into scope. Skip the
-- whole candidate even if checking an earlier &{} ran out of reductions.
applyParts : Mode → Result Term → Result Term → Result Term
applyParts _ unavailable _ = unavailable
applyParts _ unfinished unavailable = unavailable
applyParts _ unfinished _ = unfinished
applyParts (prefix _) invalid unavailable = unavailable
applyParts _ invalid _ = invalid
applyParts _ (ready f) arg = arg >>= λ a → ready (App f a)

applyEmpty : ∀ {Γ} → Nat → Result (Valid Γ) → Result Term → Result Term
applyEmpty b ctx head =
  head >>= λ f → ctx >>= λ g → emptyArgument b g f >>= λ c → ready (App f (blank c))

applyCall : ∀ {Γ} → Mode → Nat → Result (Valid Γ) → Bool → Result Term → Result Term → Result Term
applyCall m b ctx true head _ = applyEmpty b ctx head
applyCall m b ctx false head arg = applyParts m head arg

-- Bindings already supply a checked context. A unit body can defer
-- validation until it needs the domain of a literal argument.
run : ∀ {Γ} → Mode → Nat → Result (Valid Γ) → Partial → Expression → Result Term
run m b ctx ρ (atom t) = instantiate ρ t
run m b ctx ρ (call fn arg) =
  applyCall m b ctx (namedEmpty m arg) (run m b ctx ρ fn) (run m b ctx ρ arg)
run m b ctx ρ (projected k source) = run m b ctx ρ source >>= λ r → ready (Get on k r)
run m b ctx ρ (emptyCall head) = applyEmpty b ctx (run m b ctx ρ head)
run (prefix _) _ _ _ (supplied _ _) = unavailable
run (prefix _) _ _ _ (scoped _) = unavailable
run elaborate b ctx ρ (supplied head lit) =
  run elaborate b ctx ρ head >>= λ f → ctx >>= λ g → nextDomain b g f >>= λ A →
  lit ρ b g (just A) >>= λ a → ready (App f a)
run {Γ} elaborate b ctx ρ (scoped body) = body ρ b Γ

validated : Nat → (Γ : Context) → Result (Valid Γ)
validated b Γ with Run.validateContext b Γ
... | no _ = invalid
... | incomplete _ = unfinished
... | yes g = ready g

make : Expression → Partial → Body
make e ρ b Γ = run elaborate b (validated b Γ) ρ e

inScope : Expression → Body
inScope e = make e here

assign : Term → Term → Body → Body
assign A v rest b Γ = rest b (local Γ A v) >>= λ t → ready (Let A v t)

data Entry : Set where
  build : Expression → Entry
  inline : Nested → Entry
  emptyField : Entry

data Entries : List Nat → Set where
  end : Entries []
  consEntry : ∀ {k ks} → Entry → Entries ks → Entries (k ∷ ks)

_▹_ : ∀ {k ks} → Term → Entries ks → Entries (k ∷ ks)
v ▹ vs = consEntry (build (finish v)) vs

pattern _then_ f vs = consEntry (build f) vs
pattern _within_ f vs = consEntry f vs
infixr 8 _▹_ _then_ _within_

-- A raw expression or call needs no expected field type. Force that
-- computation only for a literal, which may itself depend on earlier fields.
entry : ∀ {Γ} → Partial → Nat → Valid Γ → Entry → Result (Maybe Term) → Result Term
entry ρ b g (build e) _ = run elaborate b (ready g) ρ e
entry ρ b g (inline make) expected = expected >>= make ρ b g
entry ρ b g emptyField expected = expected >>= λ where
  nothing → ready (blank asValue)
  (just A) → emptyAt b g A >>= λ c → ready (blank c)

-- Both lookups skip the target. A bare reference between it and the
-- use copies the original slot, including any outer scope restriction.
pattern reference j = build (atom (var j))

carry : Partial → Entry → Result Term
carry σ (reference j) = σ j
carry _ _ = unavailable

-- Read a dependency in the scope before the current initializer.
later : ∀ {Γ ks} → Nat → Valid Γ → Nat → Entries ks → Partial → Result Term → Result Term
later b g k end ρ A = invalid
later b g k (consEntry {j} e vs) ρ A with k == j
... | false = later b g k vs (push (carry ρ e) ρ) A
... | true = entry ρ b g e (A >>= λ T → ready (just T))

lookupField : ∀ {Γ ks} → Nat → Valid Γ → List Nat → Nat → Entries ks → Partial →
              Nat → Result Term → Result Term
lookupField b g [] i vs ρ k A = later b g k vs (push unavailable ρ) A
lookupField b g (j ∷ js) i vs ρ k A with k == j
... | true = ready (var i)
... | false = lookupField b g js (suc i) vs ρ k A

-- In declaration order every dependency has its own expected type before
-- we look up its initializer. Only referenced entries need to be available.
fieldType : Nat → (Nat → Result Term → Result Term) → Partial → Term → Result Term
fieldType k value σ (RCons on j A B) with k == j
... | true = instantiate σ A
... | false = fieldType k value (push (value j (instantiate σ A)) σ) B
fieldType _ _ _ _ = invalid

count : List Nat → Nat
count [] = 0
count (_ ∷ ks) = suc (count ks)

-- Expose the declaration in its original scope. Only an inline field needs it.
expectedRow : ∀ {Γ} → Nat → Valid Γ → Maybe Term → Result (Maybe Term)
expectedRow b g nothing = ready nothing
expectedRow b g (just A) with Run.formationOf b g (Run.infer b g A)
... | no _ = invalid
... | incomplete _ = unfinished
... | yes a with Heads.expose b g a recordType
...   | no _ = invalid
...   | incomplete _ = unfinished
...   | yes (Heads.declaration {R = R} _ _ _) = ready (just R)

-- The field being checked is always the target, even when it also
-- contains &{}. Only a later bare reference copies an existing mark.
current : Aliases
current zero = target
current (suc _) = unmarked

extend : Aliases → Entry → Aliases
extend aliases _ (suc j) = aliases j
extend aliases (reference j) zero = aliases j
extend aliases emptyField zero = emptyRef
extend _ _ zero = unmarked

-- At an argument, the candidate is the function applied to everything
-- on its left. Nested calls supply their own candidates. A projection
-- can contain a call, but its receiver is not itself the argument.
_orElse_ : Result Term → Result Term → Result Term
unavailable orElse y = y
x orElse _ = x

search : ∀ {Γ} → Nat → Valid Γ → Partial → Aliases → Result Term → Expression → Result Term
search b g ρ aliases f (atom (var j)) with aliases j
... | target = f
... | _ = unavailable
search b g ρ aliases _ (call fn arg) =
  search b g ρ aliases unavailable fn orElse search b g ρ aliases (run (prefix aliases) b (ready g) ρ fn) arg
search b g ρ aliases _ (projected _ r) = search b g ρ aliases unavailable r
search b g ρ aliases _ (emptyCall fn) = search b g ρ aliases unavailable fn
search b g ρ aliases _ (supplied fn _) = search b g ρ aliases unavailable fn
search _ _ _ _ _ _ = unavailable

caller : ∀ {Γ} → Nat → Valid Γ → Partial → Aliases → Entry → Result Term
caller b g ρ aliases (build e) = search b g ρ aliases unavailable e
caller _ _ _ _ (inline _) = unavailable
caller _ _ _ _ emptyField = unavailable

laterDomain : ∀ {Γ ks} → Nat → Valid Γ → Partial → Aliases → Entries ks → Result Term
laterDomain b g ρ aliases end = unavailable
laterDomain b g ρ aliases (consEntry v vs) with caller b g ρ aliases v
... | unavailable = laterDomain b g (push (carry ρ v) ρ) (extend aliases v) vs
... | ready f = nextDomain b g f
... | invalid = invalid
... | unfinished = unfinished

expectedField : ∀ {Γ ks} → Partial → Nat → Valid Γ → Result (Maybe Term) → List Nat →
                Nat → Entries ks → Result (Maybe Term)
expectedField ρ b g row prev k vs = row >>= resolve
  where
    resolve : Maybe Term → Result (Maybe Term)
    resolve nothing = ready nothing
    resolve (just R) with fieldType k (lookupField b g prev 0 vs ρ) (λ i → ready (var (count prev + i))) R
    ... | unavailable = laterDomain b g (push unavailable ρ) current vs >>= λ T → ready (just T)
    ... | other = other >>= λ T → ready (just T)

-- Keep one let per initializer. The inferred field types live outside
-- these lets, so close each remaining type over the value just bound.
initializers : ∀ {Γ} → Partial → (b : Nat) → Valid Γ → Result (Maybe Term) → List Nat →
               (ks : List Nat) → Entries ks →
               Result (Σ Term (λ _ → Term → Term))
initializers ρ b g _ _ [] end = ready (RNil on , λ t → t)
initializers ρ b g row prev (k ∷ ks) (consEntry e vs) =
  entry ρ b g e (expectedField ρ b g row prev k vs) >>= step
  where
    step : Term → Result (Σ Term (λ _ → Term → Term))
    step v with Run.infer b g v
    ... | no _ = invalid
    ... | incomplete _ = unfinished
    ... | yes (A , x) =
      initializers (lift inner ρ) b (local✓ g (Formed.formation (validType g x)) x)
        row (k ∷ prev) ks vs >>= λ where
        (tail , wrap) → ready (RCons on k A (ren suc (tail [ v ])) , λ t → Let A v (wrap t))

refs : (ks : List Nat) → Fields (slots ks)
refs [] = Raw.end
refs (_ ∷ ks) = var (count ks) Raw.▹ refs ks

inferLocal : Term → Body → Body
inferLocal v rest b Γ with Run.validateContext b Γ
... | no _ = invalid
... | incomplete _ = unfinished
... | yes g with Run.infer b g v
...   | no _ = invalid
...   | incomplete _ = unfinished
...   | yes (A , _) = assign A v rest b Γ

-- The initializer bindings belong inside the literal, including in an argument.
assemble : ∀ {Γ} → Partial → Nat → Valid Γ → Maybe Term → (ks : List Nat) →
           Entries ks → (Term → Term → Result Term) → Result Term
assemble ρ b g annotation ks vs use =
  initializers ρ b g (expectedRow b g annotation) [] ks vs >>= λ where
    (row , wrap) → let A = choose annotation row
                   in use A (wrap (Rec on ks (ren (count ks +_) A) (refs ks)))
  where
    choose : Maybe Term → Term → Term
    choose nothing R = R
    choose (just A) _ = A

literalAt : ∀ {Γ} → Partial → Nat → Valid Γ → Term → (ks : List Nat) → Entries ks → Result Term
literalAt ρ b g A [] end = emptyAt b g A >>= λ c → ready (blank c)
literalAt ρ b g A (k ∷ ks) vs = assemble ρ b g (just A) (k ∷ ks) vs (λ _ → ready)

makeLiteral : (ks : List Nat) → Entries ks → Nested
makeLiteral ks vs ρ b g nothing = assemble ρ b g nothing ks vs (λ _ → ready)
makeLiteral ks vs ρ b g (just A) = literalAt ρ b g A ks vs

nested : (ks : List Nat) → Entries ks → Entry
nested [] end = emptyField
nested (k ∷ ks) vs = inline (makeLiteral (k ∷ ks) vs)

recordAt : Term → (ks : List Nat) → Entries ks → Partial → Body
recordAt A ks vs ρ b Γ = validated b Γ >>= λ g → literalAt ρ b g A ks vs

pack : Term → (ks : List Nat) → Entries ks → Body → Body
pack A ks vs rest b Γ = recordAt A ks vs here b Γ >>= λ v → assign A v rest b Γ

synthesize : (ks : List Nat) → Entries ks → Body → Body
synthesize ks vs rest b Γ =
  validated b Γ >>= λ g → assemble here b g nothing ks vs (λ A v → assign A v rest b Γ)

operand : Expression → (ks : List Nat) → Entries ks → Expression
operand head [] end = emptyCall head
operand head (k ∷ ks) vs = supplied head (makeLiteral (k ∷ ks) vs)

-- The result annotation is in scope only after the last parameter.
underResult : Header → (Term → Partial → Body) → Partial → Body
underResult (result A) body ρ b Γ = instantiate ρ A >>= λ T → body T ρ b Γ
underResult (bind A h) body ρ b Γ =
  instantiate ρ A >>= λ D →
  instantiate (lift inner ρ) (signature h) >>= λ C →
  underResult h body (lift inner ρ) b (param Γ D) >>= λ t → ready (Lam D C t)

under : Header → Expression → Expression
under h body = scoped (underResult h (λ _ → make body))

returning : Header → (ks : List Nat) → Entries ks → Expression
returning h ks vs = scoped (underResult h (λ A → recordAt A ks vs))

bindValue : Expression → (Term → Body → Body) → Body → Body
bindValue value put rest b Γ = inScope value b Γ >>= λ v → put v rest b Γ

record Input : Set where
  pattern
  constructor recordReading
  field
    families : List UnitReplay.Declaration
    keys : List String
    body : Body

checkIn : F.Context → Nat → Input → Term → Result Verdict
checkIn Γ b (recordReading ds _ body) expected =
  UnitReplay.contextAfter b Γ ds >>= λ Δ →
  body b (context Δ) >>= λ t → ready (replay b (context Δ) expected t)

check : Nat → Input → Term → Result Verdict
check = checkIn F.nil

checkWithUnit : Nat → Input → Term → Result Verdict
checkWithUnit b input expected = UnitReplay.unitProfile b >>= λ Γ → checkIn Γ b input expected

open import RawConversion true public using (U)
open import TargetEmbedding using (embed)
profileUnit : Nat → Term
profileUnit n = embed (UnitReplay.profileUnit n)

module Prefix where
  open import FunctionTerms public using (var; Pi; App; Let)
  open import FunctionConversion public using (U)
  open import FunctionBinders public using (bind; result; signature; abstraction)
  open UnitReplay public using (decl; keyed; define; profileUnit)
