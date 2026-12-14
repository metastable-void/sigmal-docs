{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module NumericKeys where

open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import FunctionTerms
open import FunctionTyping using (Context; nil)
open import FunctionChecking using (Decide)
open import FunctionConversion using (U; Empty)
open import ClosedSymbols using (Key; natural)
open import KeyPayloads using (instanceAt)
import InterfaceSubstitution as I
open import FirstLabels using (module Initial)
open import IntegerProfile using (spell)
open import FamilyConstructors using (Result; ready; invalid; _>>=_)
open import RecordFieldComparison using (done)
open import NullaryProfile using (family; module WithKeys)
open import NumberDeclarations using (natKey; constructors)
open import ResolvedKeyConversion using (up; count; module Read)
import KeyedElimination as E
import ConstructorStep as C

noSites : (x y : Empty) → Decide (x ≡ y)
noSites ()
module K = E.Using noSites
module Steps = C.Using noSites
open K.D using (keyed)

-- The six inputs in order are Sym, the brand, Count, Z, S and number.
inputs = E.extend nil (U 0 ∷ var 0 ∷ U 0 ∷ var 0 ∷
  Pi (var 1) (var 2) ∷ Pi (var 2) (var 5) ∷ [])

zeroKey : Σ (Key Empty) λ z → Initial.label (spell "Zero") ≡ done z
zeroKey = _ , refl

succKey : Σ (Key Empty) λ s → Initial.label (spell "S") ≡ done s
succKey = _ , refl

cs = constructors (fst zeroKey) (fst succKey)
module R = K.Replay 6 inputs (family 5) 1 cs 0

-- S, Zero and the natural family precede the six inputs, nearest first.
brand = var 7
A = App (var 2) brand
locals = A ∷ []
ps = ren suc brand ∷ []
motive = Lam (ren suc A) (U 0) (var 8)
start = var 6

-- Inside the step branch the recursive count is at 0 and the predecessor at 1.
step : Term → Term
step v = Lam (ren suc A) (Pi (var 8) (var 9)) (Lam (var 8) (var 9) (App (var 7) v))
branch = step (var 0)

methods : Term → List (K.D.Named Term)
methods b = keyed (fst succKey) b ∷ keyed (fst zeroKey) start ∷ []
arms = methods branch

module Client = R.Client locals ps

z = App (var 2) (ren suc brand)
s = App (var 1) (ren suc brand)

order : Σ (K.Ordered cs arms) λ o → K.align cs arms ≡ ready o
order = _ , refl

recAt : Term → Term
recAt v = Client.Call.term motive [] v (K.arguments (fst order))

module Inspect = Steps.Run 6 inputs (family 5) 1 cs 0 locals ps motive []

run : Term → Result (Maybe Term)
run v = Inspect.run v arms

child = App s (var 0)
rhs = App (App (ren suc branch) (var 1)) (recAt (var 0))

atZero : run z ≡ ready (just (ren suc start))
atZero = refl

atNext : run child ≡ ready (just rhs)
atNext = refl

neutral : run (var 0) ≡ ready nothing
neutral = refl

wrongArgument : Inspect.run child (methods (step (var 1))) ≡ invalid
wrongArgument = refl

-- The eliminator now occupies the slot that held the open predecessor.
fold = App (App (App (var 0) motive) start) branch
adapter = Lam (ren suc A) (var 10) (App (var 5) (App (ren suc fold) (var 0)))
claim = Pi (ren suc A) (var 10)

module At (Γ : Context) (b : Term) where
  module H = K.Replay 6 Γ (family 5) 1 cs 0
  module Use = H.Client [] (b ∷ [])

  context : Result Context
  context = H.prepare >>= Use.instantiate >>= λ a → ready (Use.Instance.context a)

prefix : Σ Context λ Δ → WithKeys.declarations 4 ≡ done (ready Δ)
prefix = _ , refl

-- The first four images are the derived eliminator, S, Zero and their family.
-- The other six supply the signature above from the checked library.
targetBrand = up 9 natKey
assign = var 0 ∷ var 1 ∷ var 2 ∷ var 3 ∷ up 14 (instanceAt 14) ∷
  var 34 ∷ var 35 ∷ var 36 ∷ up 10 natKey ∷ var 9 ∷ []

install : Result I.Verdict
install = At.context inputs brand >>= λ Γ → At.context (fst prefix) targetBrand >>= λ Δ →
  ready (I.verdict (I.replay 6 Γ Δ claim adapter assign))

installed : install ≡ ready I.passes
installed = refl

σ = I.images assign

publicType : sub σ claim ≡ Pi (App (var 3) (up 10 natKey)) (var 10)
publicType = refl

numeral : Nat → Term
numeral zero = sub σ z
numeral (suc k) = App (sub σ s) (numeral k)

-- The step checker adds the eliminator after the predecessor.
-- Keep the eliminator, fill the predecessor, and install the dependencies.
fill : Nat → Sub
fill k zero = σ zero
fill k (suc zero) = numeral k
fill k (suc (suc j)) = σ (suc j)

-- Use the two checked steps as equations. Only the recursive call uses
-- the induction hypothesis. The result is the independent encoder's term.
module Calculation (read : Term → Result (Maybe Term))
    (baseCase : read z ≡ ready (just (ren suc start)))
    (nextCase : read child ≡ ready (just rhs)) where
  infix  4 _↝_
  infixr 5 _then_

  data _↝_ : Term → Term → Set where
    unfold : ∀ v k {r} → read v ≡ ready (just r) → sub (fill k) (recAt v) ↝ sub (fill k) r
    beta : ∀ {A B t x} → App (Lam A B t) x ↝ sub (single x) t
    under : ∀ {f x y} → x ↝ y → App f x ↝ App f y
    head : ∀ {f g x} → f ↝ g → App f x ↝ App g x
    _then_ : ∀ {t u v} → t ↝ u → u ↝ v → t ↝ v

  tally : ∀ k → App (sub σ fold) (numeral k) ↝ up 14 (count k)
  tally zero = unfold z 0 {ren suc start} baseCase
  tally (suc k) = unfold child k {rhs} nextCase then head beta then beta then under (tally k)

  agrees : ∀ k → App (sub σ adapter) (numeral k) ↝ up 10 (Read.term 4 (natural k))
  agrees k = beta then under (tally k)

open Calculation run atZero atNext public
