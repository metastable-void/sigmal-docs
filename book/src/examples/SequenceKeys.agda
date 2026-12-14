{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module SequenceKeys where

open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import FunctionTerms
open import FunctionConversion using (Steps; U; Empty; _⇒_; _▸_; keep; atom; stay; beta; subStep;
                                      stop; _then_) renaming (done to finished)
open import FunctionTyping using (Context; nil; param; local)
open import FunctionBinders using (Header; bind; result)
open import ClosedSymbols using (Key) renaming (local to site)
open import OptionWire using (first)
open import KeyPayloadTyping using (key)
open import KeyPayloads using (seq; instanceAt; point; octet) renaming (nil to empty)
open import FamilyConstructors using (Result; ready; invalid; _>>=_)
open import RecordFieldComparison using (done)
open import FirstLabels using (module Initial)
open import IntegerProfile using (spell)
open import ResolvedKeyConversion using (up; ctx; module Read)
open import NumericKeys using (module K) renaming (module Steps to CheckStep)
import InterfaceSubstitution as I
import KeyedElimination as E
open K.D using (keyed)

-- Sym, list brand, source element A, private element P, encode : A → P,
-- private list Q, empty : Q, prepend : P → Q → Q, tag : Q → Sym.
inputs = E.extend nil (U 0 ∷ var 0 ∷ U 0 ∷ U 0 ∷ Pi (var 1) (var 1) ∷
  U 0 ∷ var 0 ∷ Pi (var 3) (Pi (var 2) (var 3)) ∷ Pi (var 2) (var 8) ∷ [])

nilKey : Σ (Key Empty) λ z → Initial.label (spell "Nil") ≡ done z
nilKey = _ , refl

consKey : Σ (Key Empty) λ z → Initial.label (spell "Cons") ≡ done z
consKey = _ , refl

family : Nat → Header
family i = bind (var i) (bind (U 0) (result (U 0)))
xs = App (App (var 2) (var 1)) (var 0)
cs = keyed (fst nilKey) (result xs) ∷ keyed (fst consKey)
  (bind (var 0) (bind (up 1 xs) (result (up 2 xs)))) ∷ []

-- Cons, Nil and List precede the nine inputs.
source = App (App (var 2) (var 10)) (var 9)
ps = var 10 ∷ var 9 ∷ []
module R = K.Replay 6 inputs (family 8) 2 cs 0
motive = Lam source (U 0) (var 7)
start = var 5

-- The innermost binders are the recursive result, the tail and the head.
step : Term → Term
step h = Lam (var 9) (Pi (up 1 source) (Pi (var 8) (var 9)))
  (Lam (up 1 source) (Pi (var 8) (var 9))
    (Lam (var 8) (var 9) (App (App (var 7) h) (var 0))))
branch = step (App (var 10) (var 2))
methods : Nat → Term → List (K.D.Named Term)
methods n t = keyed (fst consKey) (up n t) ∷ keyed (fst nilKey) (up n start) ∷ []

order : ∀ n → Σ (K.Ordered cs (methods n branch)) λ o → K.align cs (methods n branch) ≡ ready o
order n = _ , refl

args : Nat → List Term
args n = K.arguments (fst (order n))

-- Nil needs no element, even if A is empty.
emptyInput = App (App (var 1) (var 10)) (var 9)
module Base = CheckStep.Run 6 inputs (family 8) 2 cs 0 [] ps motive []
module First = R.Client.Call [] ps motive [] emptyInput
base = Base.run emptyInput (methods 0 branch)
fold = First.recursor (args 0)
atNil : base ≡ ready (just (var 6))
atNil = refl

-- Only the Cons computation binds a head and a tail.
locals = var 9 ∷ up 1 source ∷ []
params = var 12 ∷ var 11 ∷ []
module Inspect = CheckStep.Run 6 inputs (family 8) 2 cs 0 locals params (up 2 motive) []
run : Term → Result (Maybe Term)
run v = Inspect.run v (methods 2 branch)
child = App (App (App (App (var 2) (var 12)) (var 11)) (var 1)) (var 0)

recAt : Term → Term
recAt v = R.Client.Call.term locals params (up 2 motive) [] v (args 2)
rhs = App (App (App (up 3 branch) (var 2)) (var 1)) (recAt (var 0))

atCons : run child ≡ ready (just rhs)
atCons = refl

neutral : run (var 0) ≡ ready nothing
neutral = refl

unencoded : Inspect.run child (methods 2 (step (var 2))) ≡ invalid
unencoded = refl

claim = Pi (ren suc source) (var 13)
adapter = Lam (ren suc source) (var 13) (App (var 5) (App (ren suc fold) (var 0)))

module At (Γ : Context) (i : Nat) (b a : Term) where
  module H = K.Replay 6 Γ (family i) 2 cs 0
  module Use = H.Client [] (b ∷ a ∷ [])

  context : Result Context
  context = H.prepare >>= Use.instantiate >>= λ x → ready (Use.Instance.context x)

-- The list brand uses one site. Keep the source element and its encoder abstract.
brand = Read.term 1 (site first)
module Target (P : Term) (tag : Nat) where
  Γ = local (param (param (ctx 1) (U 0)) (Pi (var 0) (up 3 P))) (U 0) (up 3 key)
  assign = var 0 ∷ var 1 ∷ var 2 ∷ var 3 ∷ up 8 (instanceAt tag) ∷
    up 8 (App (var 1) P) ∷ up 8 (empty P) ∷ up 8 (seq P) ∷ var 5 ∷
    up 8 P ∷ var 6 ∷ up 7 brand ∷ var 4 ∷ []

  install : Result I.Verdict
  install = At.context inputs 8 (var 10) (var 9) >>= λ src →
    At.context Γ 0 (up 6 brand) (var 5) >>= λ dst →
    ready (I.verdict (I.replay 6 src dst claim adapter assign))

  σ = I.images assign

  publicType : sub σ claim ≡ Pi (App (App (var 3) (up 7 brand)) (var 6)) (var 5)
  publicType = refl

module Text = Target point 15
module Bytes = Target octet 13

textInstalled : Text.install ≡ ready I.passes
textInstalled = refl

bytesInstalled : Bytes.install ≡ ready I.passes
bytesInstalled = refl

swapped : Target.install point 13 ≡ ready I.fails
swapped = refl

-- Contract the three branch arguments before filling the head and tail.
prepend = App (App (var 7) (App (var 10) (var 2))) (recAt (var 0))

contract : Steps rhs prepend
contract = keep (keep (beta (stay _) atom ▸ atom ▸ finished) ▸ stay _ ▸ finished) then
           keep (beta (stay _) atom ▸ stay _ ▸ finished) then
           beta (stay _) (stay _) then stop

begin : App (ren suc adapter) (var 0) ⇒ App (var 5) (App (ren suc fold) (var 0))
begin = beta (stay _) atom

module By (emptyResult consResult : Result (Maybe Term))
    (emptyCase : emptyResult ≡ ready (just (var 6)))
    (nextCase : consResult ≡ ready (just rhs)) (σ : Sub) where
  sourceList resultList : List Term → Term
  sourceList [] = App (App (σ 2) (σ 11)) (σ 10)
  sourceList (h ∷ t) = App (App (App (App (σ 1) (σ 11)) (σ 10)) h) (sourceList t)
  resultList [] = σ 6
  resultList (h ∷ t) = App (App (σ 5) (App (σ 8) h)) (resultList t)

  fill : Term → Term → Sub
  fill x t zero = σ 0
  fill x t (suc zero) = t
  fill x t (suc (suc zero)) = x
  fill x t (suc (suc (suc i))) = σ (suc i)

  -- These are raw computations. The two installations above check the assignments.
  data _↝_ : Term → Term → Set where
    baseStep : ∀ {r} → emptyResult ≡ ready (just r) →
               sub σ (First.term (args 0)) ↝ sub σ r
    consStep : ∀ {r u} → consResult ≡ ready (just r) → Steps r u → ∀ x t →
               sub (fill x t) (recAt child) ↝ sub (fill x t) u
    under : ∀ {f x y} → x ↝ y → App f x ↝ App f y
    next : ∀ {a b c} → a ↝ b → b ↝ c → a ↝ c
    ordinary : ∀ {a b} → a ⇒ b → a ↝ b

  mapped : ∀ vs → App (sub σ fold) (sourceList vs) ↝ resultList vs
  mapped [] = baseStep {var 6} emptyCase
  mapped (h ∷ t) = next (consStep {rhs} {prepend} nextCase contract h (sourceList t)) (under (mapped t))

  tagged : ∀ vs → App (sub σ adapter) (sourceList vs) ↝ App (σ 4) (resultList vs)
  tagged vs = next (ordinary (subStep τ τ (λ i → stay (τ i)) begin)) (under (mapped vs))
    where τ = consSub (sourceList vs) σ

module Calculation = By base (run child) atNil atCons

module T = Calculation Text.σ
module B = Calculation Bytes.σ

emptyText : App (Text.σ 4) (T.resultList []) ≡ up 7 (Read.term 1 (ClosedSymbols.text []))
emptyText = refl

emptyBytes : App (Bytes.σ 4) (B.resultList []) ≡ up 7 (Read.term 1 (ClosedSymbols.bytes []))
emptyBytes = refl
