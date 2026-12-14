{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module NullaryProfile where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Maybe using (just; nothing)
open import FunctionTerms using (Nat; _≡_; refl; Term; var; App; Let; []; _∷_)
open import FunctionTyping using (param; nil)
open import FunctionConversion using (U; Empty)
open import FunctionBinders using (Header; bind; result)
open import ClosedSymbols using (Input; Key; bytes)
open import RecordFieldComparison using (Attempt; andThen; done)
open import FirstLabels using (module Initial)
open import IntegerProfile using (spell)
open import FamilyConstructors using (Result; ready; invalid; unavailable; unfinished; _>>=_)
open import FamilyDependencies using (Origins; end; assumed; labels; resolve; Locator)
open import FamilyComparison using (module Declarations)
open Declarations (Key Empty)
open Using (λ a b → Initial.K.answer (Initial.K.equal a b))

-- Resolved origins in this example. The producer has Sym and one brand.
-- The consumer has Sym, both standard brands and a fresh copy's brand.
pattern symbols = 10
pattern flags = 11
pattern units = 12
pattern copy = 13

source = param (param nil (U 0)) (var 0)
target = param (param source (var 1)) (var 2)

producer : Nat → Origins source
producer b = assumed (assumed end symbols) b

consumer : Origins target
consumer = assumed (assumed (producer units) flags) copy

locate : Locator
locate copy = just 0
locate flags = just 1
locate units = just 2
locate symbols = just 3
locate _ = nothing

check : Nat → Nat → Export → Export → Result Bool
check fuel brand given wanted =
  resolve locate (labels (producer brand)) (labels consumer) >>= λ images →
  compareImported fuel source given target wanted images

family : Nat → Header
family sym = bind (var sym) (result (U 0))

nullary = result (App (var 1) (var 0))

-- The producer's two constructors occupy slots 1 and 0. Its brand is
-- at 3. On the consumer side the standard Bool brand is at 4.
slot : Bool → Nat
slot true = 0
slot false = 1

pair : Nat → Key Empty → Key Empty → Declaration
pair sym x y = coreDecl (family sym) 1 (keyed x nullary ∷ keyed y nullary ∷ [])

flag : Nat → Input Empty → Input Empty → Bool → Term → Attempt (Result Bool)
flag brand x y wanted value =
  andThen (Initial.label (spell "False")) λ f →
  andThen (Initial.label (spell "True")) λ t →
  andThen (Initial.label x) λ a → andThen (Initial.label y) λ b →
  done (check 0 brand
    (exports (pair 1 a b) value (App (var 2) (var 3)))
    (exports (pair 3 f t) (App (var (slot wanted)) (var 4)) (App (var 2) (var 4))))

atBrand : Nat → Term
atBrand i = App (var i) (var 3)

reversed = flag flags (spell "True") (spell "False")
byKey : reversed false (atBrand 0) ≡ done (ready true)
byKey = refl

secondKey : reversed true (atBrand 1) ≡ done (ready true)
secondKey = refl

sameTypeWrongValue : reversed false (atBrand 1) ≡ done (ready false)
sameTypeWrongValue = refl

copied : flag copy (spell "False") (spell "True") false (atBrand 1) ≡ done (ready false)
copied = refl

duplicate : flag flags (spell "False") (spell "False") false (atBrand 1) ≡ done invalid
duplicate = refl

wrongTag : flag flags (spell "False") (bytes (84 ∷ 114 ∷ 117 ∷ 101 ∷ [])) false (atBrand 1)
           ≡ done (ready false)
wrongTag = refl

one : Nat → Key Empty → Declaration
one sym k = coreDecl (family sym) 1 (keyed k nullary ∷ [])

-- Unit has just one constructor, with its family at 1 and source brand at 2.
unit : Nat → Nat → Input Empty → Term → Attempt (Result Bool)
unit fuel brand input value =
  andThen (Initial.label (spell "unit")) λ u → andThen (Initial.label input) λ k →
  done (check fuel brand
    (exports (one 1 k) value (App (var 1) (var 2)))
    (exports (one 3 u) (App (var 0) (var 4)) (App (var 1) (var 4))))

alias = Let (App (var 1) (var 2)) (App (var 0) (var 2)) (var 0)

waiting : unit 0 units (spell "unit") alias ≡ done unfinished
waiting = refl

transparent : unit 1 units (spell "unit") alias ≡ done (ready true)
transparent = refl

wrongBrand : unit 1 flags (spell "unit") alias ≡ done (ready false)
wrongBrand = refl

changedKey : unit 1 units (spell "Only") alias ≡ done (ready false)
changedKey = refl

missing : unit 1 99 (spell "unit") alias ≡ done unavailable
missing = refl

-- Test the family itself, before a client asks for any particular value.
shape : (Key Empty → Declaration) → Attempt (Result Bool)
shape candidate = andThen (Initial.label (spell "unit")) λ k →
  done (compare 1 source (one 1 k) (candidate k))

sameShape : shape (one 1) ≡ done (ready true)
sameShape = refl

empty : shape (λ _ → coreDecl (family 1) 1 []) ≡ done (ready false)
empty = refl

extraField : shape (λ k → coreDecl (family 1) 1
  (keyed k (bind (var 3) (result (App (var 2) (var 1)))) ∷ [])) ≡ done (ready false)
extraField = refl

-- The exported callable still takes a symbol and returns D at that symbol.
storedInstead : shape (λ k → coreDecl (family 1) 0
  (keyed k (bind (var 2) nullary) ∷ [])) ≡ done (ready false)
storedInstead = refl

twoKeys : andThen (Initial.label (spell "other")) (λ k →
  shape (λ u → coreDecl (family 1) 1 (keyed u nullary ∷ keyed k nullary ∷ [])))
  ≡ done (ready false)
twoKeys = refl

higher : shape (λ k → coreDecl (bind (var 1) (result (U 1))) 1 (keyed k nullary ∷ []))
         ≡ done (ready false)
higher = refl

module WithKeys where
  open import FunctionTyping using (Context) renaming (local to define)
  open import FunctionNormalization using (Outcome; outcome; accepted; rejected; module WithBudget)
  open import ClosedSymbols using (local)
  open import FunctionTerms using (ren)
  open import KeyPayloads using (seq; octet)
  open import OptionWire using (first; next)
  open import ResolvedKeyConversion using (ctx; up; module Read)
  open import KeyPayloadTyping using (key)

  -- Bind Sym to the checked key family applied to its payloads and the site type.
  declarations : Nat → Attempt (Result Context)
  declarations n =
    andThen (Initial.label (spell "False")) λ f →
    andThen (Initial.label (spell "True")) λ t →
    andThen (Initial.label (spell "unit")) λ u →
    done (contextAfter 1 (define (ctx n) (U 0) (up n key)) (pair 0 f t ∷ one 3 u ∷ []))

  replay : Term → Term → Attempt (Result Outcome)
  replay A a = andThen (declarations 2) λ ds → done (ds >>= λ Δ →
    ready (outcome (WithBudget.replay 1 Δ A a)))

  -- Slots 0 through 5 hold unit, Unit, True, False, Bool and Sym. Sites follow at 6 and 7.
  x = up 6 (Read.term 2 (local first))
  y = up 6 (Read.term 2 (local (next first)))
  flagType = App (var 4) x
  unitType = App (var 1) y

  trueChecks : replay flagType (App (var 2) x) ≡ done (ready accepted)
  trueChecks = refl

  falseChecks : replay flagType (App (var 3) x) ≡ done (ready accepted)
  falseChecks = refl

  unitChecks : replay unitType (App (var 0) y) ≡ done (ready accepted)
  unitChecks = refl

  otherSite : replay flagType (App (var 2) y) ≡ done (ready rejected)
  otherSite = refl

  sameBrand : replay flagType (App (var 0) x) ≡ done (ready rejected)
  sameBrand = refl

  bareSite : replay (App (var 4) (var 6)) (App (var 2) (var 6)) ≡ done (ready rejected)
  bareSite = refl

  -- Replace only the text payload type with the byte payload type.
  alternate : Nat → Term
  alternate i = up 8 (App (App (App (var i) (seq octet)) (seq octet)) (var 0))

  z = App (alternate 12) (var 6)

  validKey : replay (alternate 16) z ≡ done (ready accepted)
  validKey = refl

  wrongInstance : replay (App (var 4) z) (App (var 2) z) ≡ done (ready rejected)
  wrongInstance = refl

  -- Reusing the first site removes the mismatch in otherSite.
  merge : Nat → Nat
  merge 7 = 6
  merge i = i

  merged : replay flagType (ren merge (App (var 2) y)) ≡ done (ready accepted)
  merged = refl
