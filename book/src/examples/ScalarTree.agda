{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ScalarTree where

open import Agda.Builtin.Nat using (_<_; _-_)
open import Agda.Builtin.Bool using (true; false)
open import Agda.Builtin.Maybe using (just)
open import FunctionTerms
open import FamilyConstructors using (ready)
open import LocalDefinitions using (dropRaised; expandShift)
open import KeyPayloadTyping using (under)
open import ResolvedKeyConversion using (up)
open import ScalarInstall using (N; _⇒_; σ)
open import FiniteSums using (Layout; double; plus; size; lower; upper) renaming (single to one)
open import KeyPayloads using (value; carrier)
open import ScalarEncoding using (module Arithmetic; agrees)
open import ScalarRanges using (module Points)
open import SequenceLiterals using (Scalar; number)
import ScalarBranch as B
import NumericKeys as M

infix 4 _↝_
infixr 5 _then_

-- Only the two constructor steps returned by the natural family can fire.
data _↝_ : Term → Term → Set where
  atZero : ∀ δ {r} → B.Fold.first ≡ ready (just r) →
           sub δ (B.Fold.call B.Fold.z) ↝ sub δ r
  atNext : ∀ δ {r} → B.Fold.more ≡ ready (just r) →
           sub δ (B.Fold.call B.Fold.s) ↝ sub δ r
  beta : ∀ {A T t n} → App (Lam A T t) n ↝ (t [ n ])
  head : ∀ {f g x} → f ↝ g → App f x ↝ App g x
  argument : ∀ {f x y} → x ↝ y → App f x ↝ App f y
  _then_ : ∀ {t u v} → t ↝ u → u ↝ v → t ↝ v

along : ∀ {t u v} → t ↝ u → u ≡ v → t ↝ v
along p refl = p

module Install (δ : Sub) where
  twice : ∀ τ t → sub δ (sub τ t) ≡ sub (λ i → sub δ (τ i)) t
  twice τ = subSub δ τ (λ i → sub δ (τ i)) (λ _ → refl)

  lift : ∀ {t u} → B.Calculation._↝_ t u → sub δ t ↝ sub δ u
  lift (B.Calculation.atZero T b h {r} p)
    rewrite twice (B.fill T b h B.Z) (B.Fold.call B.Fold.z) | twice (B.fill T b h B.Z) r =
      atZero (λ i → sub δ (B.fill T b h B.Z i)) p
  lift (B.Calculation.atNext T b h n {r} p)
    rewrite twice (B.fill T b h n) (B.Fold.call B.Fold.s) | twice (B.fill T b h n) r =
      atNext (λ i → sub δ (B.fill T b h n i)) p
  lift (B.Calculation.beta {t = t} {x}) = along beta (sym (subSingle δ t x))
  lift (B.Calculation.head p) = head (lift p)
  lift (B.Calculation._then_ p q) = lift p then lift q

choose : Term → Term → Term → Nat → Term
choose T x g k = App (sub (σ T x g) B.cut) (M.numeral k)

module At (T x g : Term) where
  open B.Calculation using (numeral; select)
  δ = σ T x g
  numeralAt : ∀ n → sub δ (numeral n) ≡ M.numeral n
  numeralAt zero = refl
  numeralAt (suc n) = cong (App (sub δ B.S)) (numeralAt n)

  result : ∀ k n → App (choose T x g k) (M.numeral n) ↝ sub δ (select (n < k) (n - k))
  result k n with Install.lift δ (B.Calculation.computes k n)
  ... | p rewrite numeralAt k | numeralAt n = p

  below : ∀ k n → (n < k) ≡ true → App (choose T x g k) (M.numeral n) ↝ x
  below k n test with result k n
  ... | p rewrite test = p

  above : ∀ k n → (n < k) ≡ false → App (choose T x g k) (M.numeral n) ↝ App g (M.numeral (n - k))
  above k n test with result k n
  ... | p rewrite test = along p (cong (App g) (numeralAt (n - k)))

open M using (numeral)

decoder : Term → Term
decoder A = N ⇒ A

result : Term → Term → Term
result A X = decoder A ⇒ decoder X

-- The choice returns a function. Each branch receives the left decoder and
-- the original input. A doubled node uses that same decoder on either side.
low : Term → Term → Term → Term
low A X l = Lam (decoder A) (up 1 (decoder X))
  (Lam (up 1 N) (up 2 X) (App (up 2 l) (App (var 1) (var 0))))

high : Term → Term → Term → Term → Term
high A X r d = Lam N (up 1 (result A X))
  (Lam (up 1 (decoder A)) (up 2 (decoder X))
    (Lam (up 2 N) (up 3 X) (App (up 3 r) (App d (var 2)))))

dispatch : Term → Term → Term → Term → Term → Nat → Term
dispatch A X l r d = choose (result A X) (low A X l) (high A X r d)

assemble : Term → Term → Term → Term
assemble X h c = Lam N (up 1 X)
  (App (App (App (up 1 h) (var 0)) (up 1 c)) (var 0))

start : ∀ X h c n → App (assemble X h c) n ↝ App (App (App h n) c) n
start X h c n = along beta (cong₂ (λ u v → App (App (App u n) v) n)
                               (dropRaised n h) (dropRaised n c))

restore = B.Calculation.restore

goLow : ∀ A X l c n → App (App (low A X l) c) n ↝ App l (App c n)
goLow A X l c n = head beta then
  along beta (cong₂ (λ i f → App i (App f n)) (restore l c n) (dropRaised n c))

-- The right branch binds the offset outside the two common arguments.
use : Term → Term → Term → Term → Term
use d m c n = sub (liftS inner (single c)) (sub (liftS inner (liftS inner (single m))) d) [ n ]

three : ∀ t m c n → use (up 3 t) m c n ≡ t
three t m c n = cong (λ z → sub (liftS inner (single c)) z [ n ])
    (first ∙ cong (ren suc) (under m t)) ∙ restore t c n
  where
    first = expandShift (liftS inner (single m)) (liftS inner (liftS inner (single m)))
                        (λ _ → refl) (up 2 t)

goHigh : ∀ A X r d m c n →
  App (App (App (high A X r d) m) c) n ↝ App r (App (use d m c n) m)
goHigh A X r d m c n = head (head beta) then head beta then
  along beta (cong₂ (λ i u → App i (App (use d m c n) u)) (three r m c n)
    (cong (_[ n ]) (under c m) ∙ dropRaised n m))

module Node (A X l r d : Term) (k : Nat) (c : Term) where
  h = dispatch A X l r d k
  run = assemble X h c
  module Branch = At (result A X) (low A X l) (high A X r d)

  below : ∀ n → (n < k) ≡ true → App run (numeral n) ↝ App l (App c (numeral n))
  below n p = start X h c (numeral n) then head (head (Branch.below k n p)) then
              goLow A X l c (numeral n)

  above : ∀ n → (n < k) ≡ false → ∀ f → use d (numeral (n - k)) c (numeral n) ≡ f →
          App run (numeral n) ↝ App r (App f (numeral (n - k)))
  above n p f q = start X h c (numeral n) then head (head (Branch.above k n p)) then
    along (goHigh A X r d (numeral (n - k)) c (numeral n))
          (cong (λ t → App r (App t (numeral (n - k)))) q)

-- The natural family and its dependencies extend the key context by 14 entries.
type = λ a → up 14 (carrier a)
literal = λ a x → up 14 (value a x)

bit : Nat → Layout → Term
bit i a = up 14 (App (var i) (carrier a))

side : Nat → Layout → Layout → Term
side i a b = up 14 (App (App (var i) (carrier a)) (carrier b))

module Digit (a : Layout) (c : Term) =
  Node (type a) (type (double a)) (bit 8 a) (bit 7 a) (var 1) (size a) c
module Sum (a b : Layout) (k : Nat) (c d : Term) =
  Node (type a) (type (plus a b)) (side 5 a b) (side 4 a b) (up 3 d) k c

build : Layout → Term
build one = Lam N (up 1 (type one)) (var 25)
build (double a) = Digit.run a (build a)
build (plus a b) = Sum.run a b (size a) (build a) (build b)

Computes : Layout → Set
Computes a = ∀ n → App (build a) (numeral n) ↝ literal a (Arithmetic.pack a n)

sumStep : ∀ a b k → Computes a → Computes b → ∀ n →
  App (Sum.run a b k (build a) (build b)) (numeral n) ↝
  literal (plus a b) (Arithmetic.split k (Arithmetic.pack a) (Arithmetic.pack b) n)
sumStep a b k f g n with n < k in test
... | true = Sum.below a b k (build a) (build b) n test then argument (f n)
... | false = Sum.above a b k (build a) (build b) n test (build b)
    (three (build b) (numeral (n - k)) (build a) (numeral n)) then argument (g (n - k))

computes : ∀ a → Computes a
computes one n = beta
computes (double a) n with n < size a in test
... | true = Digit.below a (build a) n test then argument (computes a n)
... | false = Digit.above a (build a) n test (build a) (dropRaised (numeral n) (build a)) then
    argument (computes a (n - size a))
computes (plus a b) = sumStep a b (size a) (computes a) (computes b)

convert = Sum.run lower upper 0xE000 (build lower) (build upper)

-- Only validated numbers have a scalar interpretation.
correct : ∀ (s : Scalar) → App convert (numeral (number s)) ↝ literal (plus lower upper) (Points.encode s)
correct s = along (sumStep lower upper 0xE000 (computes lower) (computes upper) (number s))
                  (cong (literal (plus lower upper)) (agrees s))
