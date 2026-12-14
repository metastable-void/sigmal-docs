{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordSource where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Nat using (_+_)
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawTerms true public hiding (end; _▹_)
import RawTerms true as Raw
open import RawTyping true using (Context; local; param)
open import RawChecking true using (yes; no; incomplete)
open import NestedChecking using (module Run)
open import RecordHeads using (sort)
import NestedHeads as Heads
open import NestedTyping using (Valid; local✓; module Formed)
open import NestedReduction using (validType)
open import NestedReplay using (replay)
open import RecordReplay using (Verdict)
open import FamilyConstructors using (Result; ready; invalid; unfinished; _>>=_)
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

-- Each field can contain calls that need the context of earlier fields.
data Entries : List Nat → Set where
  end : Entries []
  _then_ : ∀ {k ks} → Body → Entries ks → Entries (k ∷ ks)

_▹_ : ∀ {k ks} → Term → Entries ks → Entries (k ∷ ks)
v ▹ vs = finish v then vs

infixr 8 _▹_ _then_

-- Keep one let per initializer. The inferred field types live outside
-- these lets, so close each remaining type over the value just bound.
initializers : ∀ {Γ} → (b : Nat) → Valid Γ → (ks : List Nat) → Entries ks →
               Result (Σ Term (λ _ → Term → Term))
initializers b g [] end = ready (RNil on , λ t → t)
initializers {Γ} b g (k ∷ ks) (make then vs) = make b Γ >>= step
  where
    step : Term → Result (Σ Term (λ _ → Term → Term))
    step v with Run.infer b g v
    ... | no _ = invalid
    ... | incomplete _ = unfinished
    ... | yes (A , x) =
      initializers b (local✓ g (Formed.formation (validType g x)) x) ks vs >>= λ where
        (tail , wrap) → ready (RCons on k A (ren suc (tail [ v ])) , λ t → Let A v (wrap t))

count : List Nat → Nat
count [] = 0
count (_ ∷ ks) = suc (count ks)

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
assemble : ∀ {Γ} → Nat → Valid Γ → (Term → Term) → (ks : List Nat) →
           Entries ks → (Term → Term → Result Term) → Result Term
assemble b g annotation ks vs use =
  initializers b g ks vs >>= λ where
    (row , wrap) → let A = annotation row
                   in use A (wrap (Rec on ks (ren (count ks +_) A) (refs ks)))

literalAt : ∀ {Γ} → Nat → Valid Γ → Term → (ks : List Nat) → Entries ks → Result Term
literalAt b g A [] end with Run.formationOf b g (Run.infer b g A)
... | no _ = invalid
... | incomplete _ = unfinished
... | yes a with Heads.expose b g a sort
...   | incomplete _ = unfinished
...   | yes _ = ready (RNil on)
...   | no _ = ready (Rec on [] (RNil on) Raw.end)
literalAt b g A (k ∷ ks) vs = assemble b g (λ _ → A) (k ∷ ks) vs (λ _ → ready)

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
... | yes g = assemble b g (λ R → R) ks vs (λ A v → assign A v rest b Γ)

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
