{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module SiteArguments where

open import Agda.Builtin.Nat using (_+_)
open import FunctionTerms using (Nat; zero; suc; Term; var; _≡_; refl; _∙_; cong; sym)
open import FunctionNormalization using (natEq)
open import FunctionSelectors using (module At)
open import WellFounded using (z≤; s≤)
open import LocalSiteReplay using (Value; brand; pair; Anchor; first; module Owner)
open import SymbolBootstrap using (module Routes; module Inference)
open import RecordFieldComparison using (Result; done; invalid; stopped; andThen)
open import ClosedSymbols using (Key; local)
open import SiteSelection using (module From; module Example)
import SiteBindings as B
import FamilyConstructors as F

open Owner Nat Nat Anchor
open Routes Nat
open Inference Nat natEq
open From using (Sites)

-- Bind the leaves from left to right. Index zero names the most recent one.
count : Value Origin → Nat
count (brand _) = 1
count (pair a b) = count b + count a

append : ∀ {L a} b → Sites b L → Sites a L → Sites (b + a) L
append zero _ ys = ys
append (suc b) xs ys zero _ = xs zero (s≤ z≤)
append (suc b) xs ys (suc i) (s≤ p) = append b (λ j q → xs (suc j) (s≤ q)) ys i p

record Leaf (src : Value Origin) : Set where
  constructor leaf
  field
    path : Route
    site : Origin
    reached : pick src path ≡ done site
open Leaf

inputs : ∀ src → Sites (count src) (Leaf src)
inputs (brand o) _ _ = leaf here o refl
inputs (pair a b) = append (count b)
  (λ i p → let l = inputs b i p in leaf (right (path l)) (site l) (reached l))
  (λ i p → let l = inputs a i p in leaf (left (path l)) (site l) (reached l))

key : Result Nat Origin → F.Result (Key Origin)
key (done o) = F.ready (local o)
key invalid = F.invalid
key (stopped _) = F.unfinished

module Client (src : Value Origin) where
  open From (count src) using (check; run)
  open At.Selection using (position; inRange)

  direct : Nat → Term → F.Result (Key Origin)
  direct k t = run k t (λ i p → site (inputs src i p))

  module Reader (v : Value Nat) (table : Table) where
    open B.Import src v table using (verification; Good)
    resolve = load src table

    through : Leaf src → F.Result (Key Origin)
    through l = key (andThen (pick v (path l)) resolve)

    agrees : Good table → ∀ l → through l ≡ F.ready (local (site l))
    agrees ok l = cong key (Reading.project resolve v (path l) ok ∙ reached l)

    replay : Nat → Term → F.Result (Key Origin)
    replay k t with verification
    ... | invalid = F.invalid
    ... | stopped _ = F.unfinished
    ... | done _ = F._>>=_ (check k t) (λ s → through (inputs src (position s) (inRange s)))

    correct : ∀ k t {ok} → verification ≡ done ok → replay k t ≡ direct k t
    correct k t with verification
    ... | invalid = λ ()
    ... | stopped _ = λ ()
    ... | done ok with check k t
    ...   | F.invalid = λ _ → refl
    ...   | F.unavailable = λ _ → refl
    ...   | F.unfinished = λ _ → refl
    ...   | F.ready s = λ _ → agrees ok (inputs src (position s) (inRange s))

module Cases where
  open B using (expected; original; renamed; collapsed; missing; owner)
  open Client expected
  open Example using (body)

  module Original = Reader original (infer original)
  module Renumbered = Reader renamed (infer renamed)

  selectsLeft : Original.replay 2 body ≡ F.ready (local (at 3 7 (brand first) first))
  selectsLeft = refl

  renumbered : Renumbered.replay 2 body ≡ Original.replay 2 body
  renumbered = Renumbered.correct 2 body refl ∙ sym (Original.correct 2 body refl)

  stale : Reader.replay renamed (infer original) 2 body ≡ F.invalid
  stale = refl

  conflict : Reader.replay collapsed (infer collapsed) 2 body ≡ F.invalid
  conflict = refl

  module Repeated = Client.Reader (pair (owner 3) (owner 3)) collapsed (infer collapsed)

  alias : Repeated.replay 2 body ≡ Original.replay 2 body
  alias = refl

  -- The body selects the left leaf, but the table still owes the right one.
  pending : Reader.replay original missing 2 body ≡ F.unfinished
  pending = refl

  nested = pair (owner 5) expected
  numbers = pair (brand 1) (pair (brand 2) (brand 0))
  module Three = Client.Reader nested numbers (infer numbers)

  middle : Three.replay 0 (var 1) ≡ Original.replay 2 body
  middle = refl

  oldest : path (inputs nested 2 (s≤ (s≤ (s≤ z≤)))) ≡ left here
  oldest = refl
