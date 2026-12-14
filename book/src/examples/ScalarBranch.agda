{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ScalarBranch where

open import Agda.Builtin.Nat using (_+_; _<_; _-_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import FunctionTerms
open import FunctionConversion using (U)
open import LocalDefinitions using (dropRaised)
open import KeyPayloadTyping using (under)
open import FamilyConstructors using (Result; ready; _>>=_)
open import NumericKeys using (module K; zeroKey; succKey; cs) renaming (module Steps to Inspect)
open import NullaryProfile using (family; source)
open import ResolvedKeyConversion using (up)
open import FunctionNormalization using (Outcome; outcome; accepted; rejected; module WithBudget)
open K.D using (keyed)

-- In the public natural family the nearest entries are S, Zero, Nat, brand and Sym.
A = App (var 2) (var 3)
module R = K.Replay 6 source (family 1) 1 cs 0

-- Derive both constructor steps with arbitrary X, base, step and predecessor.
module Fold where
  locals = U 0 ∷ var 0 ∷ Pi (up 2 A) (Pi (var 2) (var 3)) ∷ up 3 A ∷ []
  ps = var 7 ∷ []
  motive = Lam (up 4 A) (U 0) (var 4)
  arms = keyed (fst zeroKey) (var 2) ∷ keyed (fst succKey) (var 1) ∷ []
  module C = R.Client locals ps
  module Test = Inspect.Run 6 source (family 1) 1 cs 0 locals ps motive []

  order : Σ (K.Ordered cs arms) λ o → K.align cs arms ≡ ready o
  order = _ , refl

  call : Term → Term
  call v = C.Call.term motive [] v (K.arguments (fst order))

  z = App (var 5) (var 7)
  s = App (App (var 4) (var 7)) (var 0)
  body = App (App (var 2) (var 1)) (call (var 0))

  -- Name each result once so specialization shares the declaration check.
  first = Test.run z arms
  more = Test.run s arms

  atZero : first ≡ ready (just (var 3))
  atZero = refl

  atNext : more ≡ ready (just body)
  atNext = refl

  neutral : Test.run (var 0) arms ≡ ready nothing
  neutral = refl

-- With x : X and g : Nat → X, cut k n gives x below k and g (n - k) otherwise.
module Client = R.Client (U 0 ∷ var 0 ∷ Pi (up 2 A) (var 2) ∷ []) (var 6 ∷ [])
N = up 4 A
X = var 3
F = Pi N (var 4)

fold : Nat → Term → Term → Term → Term
fold i T b h = App (App (App (var i) (Lam (up i N) (U 0) (ren suc T))) b) h

-- The outer recursive result r : Nat → X is in scope before the inner match.
inspectN : Term → Term
inspectN t = fold 2 (var 5) (var 4)
  (Lam (up 2 N) (Pi (var 6) (var 7)) (Lam (var 6) (var 7) (App (var 2) t)))

step : Term → Term
step t = Lam N (Pi (up 1 F) (up 2 F)) (Lam (up 1 F) (up 2 F) (inspectN t))

cut = fold 0 F (var 1) (step (var 1))
claim = Pi N (ren suc F)

check : Term → Result Outcome
check t = R.prepare >>= Client.instantiate >>= λ c →
  ready (outcome (WithBudget.replay 8 (Client.Instance.context c) claim t))

typed : check cut ≡ ready accepted
typed = refl

-- An inner recursive result of type X cannot serve as the predecessor.
wrong : check (fold 0 F (var 1) (step (var 0))) ≡ ready rejected
wrong = refl

Z = App (var 5) (var 7)
S = App (var 4) (var 7)

-- Substitute into the same two checked steps at X and at Nat → X.
fill : Term → Term → Term → Term → Sub
fill T b h p = consSub (var 0) (consSub p (consSub h (consSub b (consSub T (λ i → var (4 + i))))))

module By (a d : Result (Maybe Term)) (base : a ≡ ready (just (var 3)))
          (next : d ≡ ready (just Fold.body)) where
  infix 4 _↝_
  infixr 5 _then_
  data _↝_ : Term → Term → Set where
    atZero : ∀ T b h {t} → a ≡ ready (just t) →
      sub (fill T b h Z) (Fold.call Fold.z) ↝ sub (fill T b h Z) t
    atNext : ∀ T b h p {t} → d ≡ ready (just t) →
      sub (fill T b h p) (Fold.call Fold.s) ↝ sub (fill T b h p) t
    beta : ∀ {A B t x} → App (Lam A B t) x ↝ (t [ x ])
    head : ∀ {f g x} → f ↝ g → App f x ↝ App g x
    _then_ : ∀ {t u v} → t ↝ u → u ↝ v → t ↝ v

  initial : ∀ T b h → App (fold 0 T b h) Z ↝ b
  initial T b h = atZero T b h base

  advance : ∀ T b h p → App (fold 0 T b h) (App S p) ↝ App (App h p) (App (fold 0 T b h) p)
  advance T b h p = atNext T b h p next

  call : Term → Term → Term
  call k n = App (App cut k) n

  onZero : ∀ n → call Z n ↝ App (var 1) n
  onZero n = head (initial F (var 1) (step (var 1)))

  after : Term → Term
  after k = Lam N (Pi (var 4) (var 5))
    (Lam (var 4) (var 5) (App (up 2 (App cut k)) (var 1)))

  inspect : ∀ k n → call (App S k) n ↝ App (fold 0 X (var 2) (after k)) n
  inspect k n = head (advance F (var 1) (step (var 1)) k then head beta then beta)

  before : ∀ k → call (App S k) Z ↝ var 2
  before k = inspect k Z then initial X (var 2) (after k)

  -- Removing the two inner binders restores the reference to the outer result.
  restore : ∀ t n r → (sub (liftS inner (single n)) (up 2 t) [ r ]) ≡ t
  restore t n r = cong (_[ r ]) (under n t) ∙ dropRaised r t

  along : ∀ {t u v} → t ↝ u → u ≡ v → t ↝ v
  along d refl = d

  both : ∀ k n → call (App S k) (App S n) ↝ call k n
  both k n = inspect k (App S n) then advance X (var 2) (after k) n then head beta then
    along beta (cong₂ App (restore (App cut k) n r) (dropRaised r n))
    where r = App (fold 0 X (var 2) (after k)) n

  numeral : Nat → Term
  numeral zero = Z
  numeral (suc n) = App S (numeral n)

  select : Bool → Nat → Term
  select true _ = var 2
  select false m = App (var 1) (numeral m)

  computes : ∀ k n → call (numeral k) (numeral n) ↝ select (n < k) (n - k)
  computes zero n = onZero (numeral n)
  computes (suc k) zero = before (numeral k)
  computes (suc k) (suc n) = both (numeral k) (numeral n) then computes k n

module Calculation = By Fold.first Fold.more Fold.atZero Fold.atNext
