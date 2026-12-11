{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module FamilyDependencies where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (_==_)
open import FunctionTerms
open import FunctionTyping using (Context; nil; param; local)
open import FunctionConversion using (U)
open import FunctionBinders using (Header; result; bind)
open import ConstructorExport using (raiseBy)
open import FamilyConstructors using (Result; ready; invalid; unavailable; unfinished; _>>=_)
open import FamilyComparison using (module Declarations)
open Declarations Nat
open Using _==_

-- These labels stand for declarations recovered from the pinned inputs.
-- The same label can appear at different slots in the two contexts.
pattern carrier = 10
pattern spare = 11
pattern fiber = 12
pattern point = 13
pattern payload = 14
pattern extra = 15
pattern saved = 16
pattern replacement = 17

-- One independently recovered origin per context entry, including aliases.
data Origins : Context → Set where
  end : Origins nil
  assumed : ∀ {Γ A} → Origins Γ → Nat → Origins (param Γ A)
  defined : ∀ {Γ A t} → Origins Γ → Nat → Origins (local Γ A t)

labels : ∀ {Γ} → Origins Γ → List Nat
labels end = []
labels (assumed env k) = k ∷ labels env
labels (defined env k) = k ∷ labels env

originAt : List Nat → Nat → Maybe Nat
originAt [] _ = nothing
originAt (j ∷ _) zero = just j
originAt (_ ∷ js) (suc i) = originAt js i

-- The resolver names a destination slot. Check it against the independently
-- identified declaration in that slot before handing it to the type checker.
Locator = Nat → Maybe Nat

recover : Locator → List Nat → Nat → Result Term
recover locate dest k with locate k
... | nothing = unavailable
... | just i with originAt dest i
...   | nothing = invalid
...   | just j with k == j
...     | true = ready (var i)
...     | false = invalid

resolve : Locator → List Nat → List Nat → Result (List Term)
resolve locate [] dest = ready []
resolve locate (k ∷ ks) dest = recover locate dest k >>= λ t →
  resolve locate ks dest >>= λ ts → ready (t ∷ ts)

run : ∀ {Γ Δ} → Nat → Origins Γ → Export → Origins Δ → Locator → Export → Result Bool
run {Γ} {Δ} fuel source x target locate y = resolve locate (labels source) (labels target) >>= λ xs →
  compareImported fuel Γ x Δ y xs

-- The producer binds A, B, F : A → U 0, x : A, then v : F x.
sourceF = param (param (param nil (U 0)) (U 0)) (Pi (var 1) (U 0))
sourceX = param sourceF (var 2)
source = param sourceX (App (var 1) (var 0))
sourceIds : Origins source
sourceIds = assumed (assumed (assumed (assumed (assumed end carrier) spare) fiber) point) payload

-- The consumer binds Extra, B, A, x : A, F : A → U 0, then v : F x.
targetA = param (param (param nil (U 0)) (U 0)) (U 0)
targetX = param targetA (var 0)
targetF = param targetX (Pi (var 1) (U 0))
target = param targetF (App (var 0) (var 1))
targetIds : Origins target
targetIds = assumed (assumed (assumed (assumed (assumed (assumed end extra) spare) carrier) point) fiber) payload

-- This request's resolver exposes v, F, x, A and B in slots 0 through 4.
-- No lookup of the consumer's extra declaration is needed.
locations : Locator
locations payload = just 0
locations fiber = just 1
locations point = just 2
locations carrier = just 3
locations spare = just 4
locations _ = nothing

-- Hold stores an F x and Spare stores a B. Both return D x.
-- Field types start under tag and self. The result additionally binds the field.
packet : Bool → Nat → Nat → Nat → Nat → Declaration
packet holdFirst a b f x = decl (bind (var a) (result (U 0))) (table holdFirst)
  where
    makeCtor : Nat → Term → Named Header
    makeCtor k t = keyed k (bind (raiseBy 2 t) (result (App (var 2) (raiseBy 3 (var x)))))
    hold = makeCtor 0 (App (var f) (var x))
    other = makeCtor 1 (var b)
    table : Bool → List (Named Header)
    table true = hold ∷ other ∷ []
    table false = other ∷ hold ∷ []

producer = exports (packet true 4 3 2 1) (App (var 1) (var 3)) (App (var 2) (var 4))
consumerUsing : Nat → Export
consumerUsing b = exports (packet false 3 b 1 2) (App (var 0) (var 3)) (App (var 2) (var 5))
consumer = consumerUsing 4

reordered : run 0 sourceIds producer targetIds locations consumer ≡ ready true
reordered = refl

-- Keeping the body Hold v intact, change only Spare's payload from B to Extra.
extra-in-constructor : run 0 sourceIds producer targetIds locations (consumerUsing 5) ≡ ready false
extra-in-constructor = refl

-- A positional assignment sends F to x, whose type fails the check.
positional : compareImported 0 source producer target consumer
  (var 0 ∷ var 1 ∷ var 2 ∷ var 3 ∷ var 4 ∷ []) ≡ invalid
positional = refl

-- This snapshot offers another assumed type at B's former position. B is absent.
redirected : Origins target
redirected = assumed (assumed (assumed (assumed (assumed (assumed end extra) replacement) carrier) point) fiber) payload
newLocations : Locator
newLocations spare = nothing
newLocations k = locations k

missing-origin : run 0 sourceIds producer redirected newLocations consumer ≡ unavailable
missing-origin = refl

stale-location : run 0 sourceIds producer redirected locations consumer ≡ invalid
stale-location = refl

-- Erase the origin labels and the same positions still pass every type check,
-- even with the replacement in B's former slot.
without-origin-check : compareImported 0 source producer target consumer
  (var 0 ∷ var 2 ∷ var 1 ∷ var 4 ∷ var 3 ∷ []) ≡ ready true
without-origin-check = refl

-- A second source reference to x comes through a transparent local alias.
-- Both references resolve to the same consumer binding.
alias = local source (var 4) (var 1)
aliasIds : Origins alias
aliasIds = defined sourceIds point
viaAlias = exports (packet true 5 4 3 0) (App (var 1) (var 4)) (App (var 2) (var 3))

shared-origin : run 4 aliasIds viaAlias targetIds locations consumer ≡ ready true
shared-origin = refl

-- The destination can also expose x through a checked alias. The resolver
-- can select either slot. The destination result still uses the original x.
targetAlias = local target (var 3) (var 2)
aliasTargetIds : Origins targetAlias
aliasTargetIds = defined targetIds point
aliasConsumer = exports (packet false 4 5 2 3) (App (var 0) (var 4)) (App (var 2) (var 6))
originalSlots : Locator
originalSlots k with locations k
... | just i = just (suc i)
... | nothing = nothing
throughAlias : Locator
throughAlias point = just 0
throughAlias k = originalSlots k

first-path : run 4 sourceIds producer aliasTargetIds originalSlots aliasConsumer ≡ ready true
first-path = refl

second-path : run 4 sourceIds producer aliasTargetIds throughAlias aliasConsumer ≡ ready true
second-path = refl

-- Saved is a transparent type alias. Both candidate bodies are well typed.
-- Wrapping Saved in a constructor makes it a dependency of the export.
two = param (param nil (U 0)) (U 0)
withSaved : Term → Context
withSaved value = local two (U 0) value
savedSource : Origins (withSaved (var 1))
savedSource = defined (assumed (assumed end carrier) spare) saved
savedTarget : ∀ t → Origins (withSaved t)
savedTarget t = defined (assumed (assumed end spare) carrier) saved

savedLocations : Locator
savedLocations saved = just 0
savedLocations carrier = just 1
savedLocations spare = just 2
savedLocations _ = nothing

wrapped = decl (result (U 0)) (keyed 0 (result (var 0)) ∷
  keyed 1 (bind (var 1) (result (var 1))) ∷ [])
emptyValue = exports wrapped (var 1) (var 2)
compareSaved : Nat → Term → Result Bool
compareSaved fuel t = run fuel savedSource emptyValue (savedTarget t) savedLocations emptyValue

same-body : compareSaved 3 (var 0) ≡ ready true
same-body = refl

different-body : compareSaved 3 (var 1) ≡ invalid
different-body = refl

body-check-incomplete : compareSaved 0 (var 0) ≡ unfinished
body-check-incomplete = refl
