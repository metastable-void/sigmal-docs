{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordSource where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Nat using (_+_)
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawTerms true public
open import RawTyping true using (Context; local)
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

-- Form the body in the context installed by the source declarations.
Body = Nat → Context → Result Term

finish : Term → Body
finish t _ _ = ready t

assign : Term → Term → Body → Body
assign A v rest b Γ = rest b (local Γ A v) >>= λ t → ready (Let A v t)

-- Keep one let per initializer. The inferred field types live outside
-- these lets, so close each remaining type over the value just bound.
initializers : ∀ {Γ} → (b : Nat) → Valid Γ → (ks : List Nat) → Fields (slots ks) →
               Result (Σ Term (λ _ → Term → Term))
initializers b g [] end = ready (RNil on , λ t → t)
initializers b g (k ∷ ks) (v ▹ vs) with Run.infer b g v
... | no _ = invalid
... | incomplete _ = unfinished
... | yes (A , x) =
  initializers b (local✓ g (Formed.formation (validType g x)) x) ks vs >>= λ where
    (tail , wrap) → ready (RCons on k A (ren suc (tail [ v ])) , λ t → Let A v (wrap t))

count : List Nat → Nat
count [] = 0
count (_ ∷ ks) = suc (count ks)

refs : (ks : List Nat) → Fields (slots ks)
refs [] = end
refs (_ ∷ ks) = var (count ks) ▹ refs ks

inferLocal : Term → Body → Body
inferLocal v rest b Γ with Run.validateContext b Γ
... | no _ = invalid
... | incomplete _ = unfinished
... | yes g with Run.infer b g v
...   | no _ = invalid
...   | incomplete _ = unfinished
...   | yes (A , _) = assign A v rest b Γ

assemble : (Term → Term) → (ks : List Nat) → Fields (slots ks) → Body → Body
assemble annotation ks vs rest b Γ with Run.validateContext b Γ
... | no _ = invalid
... | incomplete _ = unfinished
... | yes g =
  initializers b g ks vs >>= λ where
    (row , wrap) → let A = annotation row
                   in assign A (wrap (Rec on ks (ren (count ks +_) A) (refs ks))) rest b Γ

-- Only a universe expectation selects the type reading of &{}.
pack : Term → (ks : List Nat) → Fields (slots ks) → Body → Body
pack A [] end rest b Γ with Run.validateContext b Γ
... | no _ = invalid
... | incomplete _ = unfinished
... | yes g with Run.formationOf b g (Run.infer b g A)
...   | no _ = invalid
...   | incomplete _ = unfinished
...   | yes a with Heads.expose b g a sort
...     | incomplete _ = unfinished
...     | yes _ = assign A (RNil on) rest b Γ
...     | no _ = assign A (Rec on [] (RNil on) end) rest b Γ
pack A (k ∷ ks) vs rest b Γ = assemble (λ _ → A) (k ∷ ks) vs rest b Γ

synthesize : (ks : List Nat) → Fields (slots ks) → Body → Body
synthesize = assemble (λ R → R)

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
open import FunctionBinders using (module Syntax)
open Syntax true public
open import TargetEmbedding using (embed)
profileUnit : Nat → Term
profileUnit n = embed (UnitReplay.profileUnit n)

module Prefix where
  open import FunctionTerms public using (var; Pi; App; Let)
  open import FunctionConversion public using (U)
  open import FunctionBinders public using (bind; result; signature; abstraction)
  open UnitReplay public using (decl; keyed; define; profileUnit)
