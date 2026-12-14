{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module FinEncoding where

open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import FunctionTerms
open import FunctionConversion using (Steps; U; Empty; _▸_; keep; atom; stay; beta;
                                      stop; _then_) renaming (done to end′)
open import FunctionTyping using (nil)
open import FunctionBinders using (bind; result)
open import ClosedSymbols using (Key)
open import FamilyConstructors using (Result; ready; invalid; _>>=_)
open import RecordFieldComparison using (done)
open import FirstLabels using (module Initial)
open import IntegerProfile using (spell)
open import ResolvedKeyConversion using (up)
open import NumericKeys using (module K) renaming (module Steps to CheckStep)
import KeyedElimination as E
open K.D using (keyed)
open import OptionWire using (Fin; first; next; Byte)
open import FunctionNormalization using (Outcome; outcome; accepted; module WithBudget)
open import IntegerConversions using (magnitude)
open import OctetEncoding using (Digits; increase; low; encode; agrees)
open import KeyPayloads using (zeros)
open import KeyPayloadTyping using (module Literals)

-- Sym, the Fin brand, Nat, S, the result type P, zero : P and bump : P → P.
inputs = E.extend nil (U 0 ∷ var 0 ∷ U 0 ∷ Pi (var 0) (var 1) ∷
                       U 0 ∷ var 0 ∷ Pi (var 1) (var 2) ∷ [])

firstKey : Σ (Key Empty) λ z → Initial.label (spell "First") ≡ done z
firstKey = _ , refl

nextKey : Σ (Key Empty) λ z → Initial.label (spell "Next") ≡ done z
nextKey = _ , refl

-- The brand is uniform. The bound is the index.
family = bind (var 6) (bind (var 5) (result (U 0)))
before = App (App (var 2) (var 1)) (var 0)
after = App (App (var 2) (var 1)) (App (var 6) (var 0))
cs = keyed (fst firstKey) (bind (var 6) (result after)) ∷
     keyed (fst nextKey) (bind (var 6) (bind before (result (ren suc after)))) ∷ []

module R = K.Replay 8 inputs family 1 cs 0
-- Nearest first: Next, First, Fin, bump, zero, P, S, Nat, brand, Sym.
atK = App (App (var 3) (var 9)) (var 0)
motive = Lam (var 7) (Pi atK (U 0)) (Lam atK (U 0) (var 7))
base = Lam (var 7) (var 6) (var 5)
ih = Pi (var 7) (var 8)

step : Term → Term
step t = Lam (var 7) (Pi atK ih) (Lam atK ih (Lam (var 7) (var 8) (App (var 6) t)))
branch = step (var 0)

methods : Nat → Term → List (K.D.Named Term)
methods n t = keyed (fst nextKey) (up n t) ∷ keyed (fst firstKey) (up n base) ∷ []

order : ∀ n → Σ (K.Ordered cs (methods n branch)) λ o → K.align cs (methods n branch) ≡ ready o
order n = _ , refl

args : Nat → List Term
args n = K.arguments (fst (order n))

module First where
  locals = var 7 ∷ []
  ps = var 9 ∷ []
  index = App (var 7) (var 0) ∷ []
  input = App (App (var 2) (var 9)) (var 0)
  module Check = CheckStep.Run 8 inputs family 1 cs 0 locals ps (up 1 motive) index
  run = Check.run input (methods 1 branch)
  lhs = R.Client.Call.term locals ps (up 1 motive) index input (args 1)
  rhs = App (up 2 base) (var 1)
  checked : run ≡ ready (just rhs)
  checked = refl

  reduces : Steps rhs (var 6)
  reduces = beta (stay _) atom then stop

module Next where
  locals = var 7 ∷ atK ∷ []
  ps = var 10 ∷ []
  index = App (var 8) (var 1) ∷ []
  input = App (App (App (var 2) (var 10)) (var 1)) (var 0)
  module Check = CheckStep.Run 8 inputs family 1 cs 0 locals ps (up 2 motive) index
  run = Check.run input (methods 2 branch)
  call = R.Client.Call.term locals ps (up 2 motive)
  lhs = call index input (args 2)
  rec = call (var 1 ∷ []) (var 0) (args 2)
  rhs = App (App (App (up 3 branch) (var 2)) (var 1)) rec
  checked : run ≡ ready (just rhs)
  checked = refl

  reduces : Steps rhs (App (var 6) rec)
  reduces = keep (keep (beta (stay _) atom ▸ atom ▸ end′) ▸ stay _ ▸ end′) then
            keep (beta (stay _) atom ▸ stay _ ▸ end′) then
            beta (stay _) (stay _) then stop

  wrongInput : Check.run input (methods 2 (step (var 1))) ≡ invalid
  wrongInput = refl

  wrongBound : Check.run (var 0) (methods 2 branch) ≡ invalid
  wrongBound = refl

  neutral : CheckStep.Run.run 8 inputs family 1 cs 0 locals ps (up 2 motive)
            (var 1 ∷ []) (var 0) (methods 2 branch) ≡ ready nothing
  neutral = refl

-- In the client the eliminator occupies slot zero.
module Client = R.Client [] (var 8 ∷ [])
fold = App (App (App (var 0) (ren suc motive)) (ren suc base)) (ren suc branch)
claim = Pi (var 8) (Pi (App (App (var 4) (var 10)) (var 0)) (var 8))

check : Result Outcome
check = R.prepare >>= Client.instantiate >>= λ c →
  ready (outcome (WithBudget.replay 8 (Client.Instance.context c) claim fold))

typed : check ≡ ready accepted
typed = refl

-- The trace follows the two checked steps with the same arguments throughout.
module By (a b : Result (Maybe Term)) (atFirst : a ≡ ready (just First.rhs))
          (atNext : b ≡ ready (just Next.rhs)) (σ : Sub) (z : Term) where
  numeral : Nat → Term
  numeral zero = z
  numeral (suc k) = App (σ 7) (numeral k)

  position : ∀ {n} → Fin n → Term
  position (first {k}) = App (App (σ 2) (σ 9)) (numeral k)
  position (next {k} i) = App (App (App (σ 1) (σ 9)) (numeral k)) (position i)

  call : ∀ {n} → Fin n → Term
  call {n} i = App (App (sub σ fold) (numeral n)) (position i)

  repeat : Nat → Term
  repeat zero = σ 5
  repeat (suc k) = App (σ 4) (repeat k)

  baseAt : Nat → Sub
  baseAt k zero = σ 0
  baseAt k (suc zero) = numeral k
  baseAt k (suc (suc i)) = σ (suc i)

  stepAt : ∀ {n} → Fin n → Sub
  stepAt i zero = σ 0
  stepAt i (suc zero) = position i
  stepAt {n} i (suc (suc j)) = baseAt n (suc j)

  data _↝_ : Term → Term → Set where
    initial : ∀ k {r t} → a ≡ ready (just r) → Steps r t →
              sub (baseAt k) First.lhs ↝ sub (baseAt k) t
    successor : ∀ {n r t} (i : Fin n) → b ≡ ready (just r) → Steps r t →
                sub (stepAt i) Next.lhs ↝ sub (stepAt i) t
    under : ∀ {x y} → x ↝ y → App (σ 4) x ↝ App (σ 4) y
    compose : ∀ {x y t} → x ↝ y → y ↝ t → x ↝ t

  computes : ∀ {n} (i : Fin n) → call i ↝ repeat (magnitude i)
  computes (first {k}) = initial k atFirst First.reduces
  computes (next i) = compose (successor i atNext Next.reduces) (under (computes i))

  -- State exactly what the two supplied operations still have to establish.
  module WithDigits (Gives : Term → Digits 8 → Set)
      (start : Gives (σ 5) (zeros 8))
      (bump : ∀ {x d} → Gives x d → Gives (App (σ 4) x) (low 8 (increase 8 d))) where
    interpret : ∀ {n} (i : Fin n) → Gives (repeat (magnitude i)) (encode 8 i)
    interpret first = start
    interpret (next i) = bump (interpret i)

    byte : ∀ (i : Byte) → Gives (repeat (magnitude i)) (fst (Literals.byte i))
    byte i = along (agrees i) (interpret i)
      where
      along : ∀ {x y} → x ≡ y → Gives (repeat (magnitude i)) x → Gives (repeat (magnitude i)) y
      along refl p = p

module Calculation = By First.run Next.run First.checked Next.checked
