{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordSource where

open import Agda.Builtin.Bool using (true; false)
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

-- Form the body in the context installed by the source declarations.
Body = Nat → Context → Result Term

finish : Term → Body
finish t _ _ = ready t

assign : Term → Term → Body → Body
assign A v rest b Γ = rest b (local Γ A v) >>= λ t → ready (Let A v t)

Nested = ∀ {Γ} → Nat → Valid Γ → Maybe Term → Result Term

data Entry : Set where
  raw : Term → Entry
  build : Body → Entry
  inline : Nested → Entry

data Entries : List Nat → Set where
  end : Entries []
  consEntry : ∀ {k ks} → Entry → Entries ks → Entries (k ∷ ks)

pattern _▹_ v vs = consEntry (raw v) vs
pattern _then_ f vs = consEntry (build f) vs
pattern _within_ f vs = consEntry (inline f) vs
infixr 8 _▹_ _then_ _within_

-- An unavailable slot matters only when the expected field type uses it.
Partial = Nat → Result Term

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

-- A later raw initializer can supply a type only in the current scope.
later : ∀ {ks} → Nat → Entries ks → Partial → Result Term
later k end σ = invalid
later k (consEntry {j} e vs) σ with k == j
... | false = later k vs (push unavailable σ)
... | true with e
...   | raw v = instantiate σ v
...   | _ = unavailable

lookupField : ∀ {ks} → List Nat → Nat → Entries ks → Nat → Result Term
lookupField [] i vs k = later k vs (push unavailable (λ n → ready (var n)))
lookupField (j ∷ js) i vs k with k == j
... | true = ready (var i)
... | false = lookupField js (suc i) vs k

-- Walk the declaration in dependency order, looking up values by source key.
fieldType : Nat → (Nat → Result Term) → Partial → Term → Result Term
fieldType k value σ (RCons on j A B) with k == j
... | true = instantiate σ A
... | false = fieldType k value (push (value j) σ) B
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

readEntry : ∀ {Γ ks} → Nat → Valid Γ → Result (Maybe Term) → List Nat →
            Nat → Entries ks → Entry → Result Term
readEntry b g row prev k vs (raw t) = ready t
readEntry {Γ} b g row prev k vs (build make) = make b Γ
readEntry b g row prev k vs (inline make) = row >>= λ where
  nothing → make b g nothing
  (just R) → fieldType k (lookupField prev 0 vs) (λ i → ready (var (count prev + i))) R
             >>= λ T → make b g (just T)

-- Keep one let per initializer. The inferred field types live outside
-- these lets, so close each remaining type over the value just bound.
initializers : ∀ {Γ} → (b : Nat) → Valid Γ → Result (Maybe Term) → List Nat →
               (ks : List Nat) → Entries ks →
               Result (Σ Term (λ _ → Term → Term))
initializers b g _ _ [] end = ready (RNil on , λ t → t)
initializers b g row prev (k ∷ ks) (consEntry e vs) =
  readEntry b g row prev k vs e >>= step
  where
    step : Term → Result (Σ Term (λ _ → Term → Term))
    step v with Run.infer b g v
    ... | no _ = invalid
    ... | incomplete _ = unfinished
    ... | yes (A , x) =
      initializers b (local✓ g (Formed.formation (validType g x)) x)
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
assemble : ∀ {Γ} → Nat → Valid Γ → Maybe Term → (ks : List Nat) →
           Entries ks → (Term → Term → Result Term) → Result Term
assemble b g annotation ks vs use =
  initializers b g (expectedRow b g annotation) [] ks vs >>= λ where
    (row , wrap) → let A = choose annotation row
                   in use A (wrap (Rec on ks (ren (count ks +_) A) (refs ks)))
  where
    choose : Maybe Term → Term → Term
    choose nothing R = R
    choose (just A) _ = A

literalAt : ∀ {Γ} → Nat → Valid Γ → Term → (ks : List Nat) → Entries ks → Result Term
literalAt b g A [] end with Run.formationOf b g (Run.infer b g A)
... | no _ = invalid
... | incomplete _ = unfinished
... | yes a with Heads.expose b g a sort
...   | incomplete _ = unfinished
...   | yes _ = ready (RNil on)
...   | no _ = ready (Rec on [] (RNil on) Raw.end)
literalAt b g A (k ∷ ks) vs = assemble b g (just A) (k ∷ ks) vs (λ _ → ready)

nested : (ks : List Nat) → Entries ks → Nested
nested ks vs b g nothing = assemble b g nothing ks vs (λ _ → ready)
nested ks vs b g (just A) = literalAt b g A ks vs

recordAt : Term → (ks : List Nat) → Entries ks → Body
recordAt A ks vs b Γ with Run.validateContext b Γ
... | no _ = invalid
... | incomplete _ = unfinished
... | yes g = literalAt b g A ks vs

pack : Term → (ks : List Nat) → Entries ks → Body → Body
pack A ks vs rest b Γ = recordAt A ks vs b Γ >>= λ v → assign A v rest b Γ

synthesize : (ks : List Nat) → Entries ks → Body → Body
synthesize ks vs rest b Γ with Run.validateContext b Γ
... | no _ = invalid
... | incomplete _ = unfinished
... | yes g = assemble b g nothing ks vs (λ A v → assign A v rest b Γ)

-- Infer the function after all arguments to its left, in the caller's context.
operand : Body → (ks : List Nat) → Entries ks → Body
operand head ks vs b Γ = head b Γ >>= applyTo
  where
    applyTo : Term → Result Term
    applyTo f with Run.validateContext b Γ
    ... | no _ = invalid
    ... | incomplete _ = unfinished
    ... | yes g with Run.functionOf b g (Run.infer b g f)
    ...   | no _ = invalid
    ...   | incomplete _ = unfinished
    ...   | yes (A , _ , _) = literalAt b g A ks vs >>= λ v → ready (App f v)

call : Body → Body → Body
call fn arg b Γ = fn b Γ >>= λ f → arg b Γ >>= λ a → ready (App f a)

projected : Nat → Body → Body
projected k source b Γ = source b Γ >>= λ r → ready (Get on k r)

-- The result annotation is in scope only after the last parameter.
underResult : Header → (Term → Body) → Body
underResult (result A) body = body A
underResult (bind A h) body b Γ =
  underResult h body b (param Γ A) >>= λ t → ready (Lam A (signature h) t)

under : Header → Body → Body
under h body = underResult h (λ _ → body)

returning : Header → (ks : List Nat) → Entries ks → Body
returning h ks vs = underResult h (λ A → recordAt A ks vs)

bindValue : Body → (Term → Body → Body) → Body → Body
bindValue value put rest b Γ = value b Γ >>= λ v → put v rest b Γ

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
