{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordChildReplay where

open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (_,_)
open import FunctionTerms
open import FunctionTyping using (nil; param)
open import FunctionConversion using (U)
open import FunctionBinders using (result; bind)
open import RecordFieldComparison using (Attempt; done; invalid; pending; andThen)
open import PositiveFields using (left; right; key; tag)
open import RecordAnswerPaths using (module Search)
open import RecordChildren using (Frame; leaf; row; apply; select; module Open)

kind = result (U 0)
one : Nat → Frame → Frame
one k a = row ((k , a) ∷ [])

pair : Frame → Frame → Frame
pair l r = row ((left , l) ∷ (right , r) ∷ [])

module PairTree where
  -- Under N and Tree bind left.tag, left.child, right.child in that order.
  base = param (param nil (U 0)) (U 0)
  tagged : Term → Term → Frame
  tagged n x = row ((tag , leaf n) ∷ (key , leaf x) ∷ [])
  rightSide = one key (leaf (var 2))
  fields = pair (tagged (var 1) (var 1)) rightSide
  module B = Open base 0 kind 0 fields

  paths : andThen (B.derive 0) (λ d → done (apply B.Hit.route (B.Plan.hits d))) ≡
    done (just (row ((left , leaf (left ∷ key ∷ [])) ∷ (right , leaf (right ∷ key ∷ [])) ∷ [])))
  paths = refl

  expected : Term → Term → Term → Maybe Frame
  expected f x y = just (pair (leaf (App f x)) (leaf (App f y)))

  abstract-goals : andThen (B.derive 0) (λ d → done (B.Plan.types d)) ≡
                   done (expected (var 3) (var 1) (var 0))
  abstract-goals = refl

  -- In the client, newest first: rec, y, x, n, P, Tree, N.
  withMotive = param base (Pi (var 0) (U 0))
  inputs = param (param (param withMotive (var 2)) (var 2)) (var 3)
  Δ = param inputs (Pi (var 4) (App (var 4) (var 0)))
  tail = var 4 ∷ var 5 ∷ var 6 ∷ []
  x = var 2
  y = var 1
  n = var 3
  literal = pair (tagged n x) (one key (leaf y))
  swapped = row ((right , one key (leaf y)) ∷
             (left , row ((key , leaf x) ∷ (tag , leaf n) ∷ [])) ∷ [])

  run : Frame → Attempt (Maybe Frame)
  run v = andThen (B.check 0 Δ v tail (var 0)) λ a → done (B.Instance.Applied.terms a)
  direct : run literal ≡ done (expected (var 0) x y)
  direct = refl
  reordered : run swapped ≡ done (expected (var 0) x y)
  reordered = refl
  moved-values : run (pair (tagged n y) (one key (leaf x))) ≡ done (expected (var 0) y x)
  moved-values = refl
  targets : andThen (B.check 0 Δ swapped tail (var 0)) (λ a → done (B.Instance.Applied.targets a)) ≡
            done (expected (var 4) x y)
  targets = refl

  -- The original child key is absent from the shorter answer path.
  answer : List Nat → Attempt (Maybe Term)
  answer ks = andThen (run swapped) λ ts → done (select ts ks)
  on-right : answer (right ∷ []) ≡ done (just (App (var 0) y))
  on-right = refl
  too-far : answer (right ∷ key ∷ []) ≡ done nothing
  too-far = refl
  no-tag : answer (tag ∷ []) ≡ done nothing
  no-tag = refl

  wrong-tag : run (pair (tagged x x) (one key (leaf y))) ≡ invalid
  wrong-tag = refl
  missing-tag : run (pair (one key (leaf x)) (one key (leaf y))) ≡ invalid
  missing-tag = refl
  extra-tag : run (pair (tagged n x) (tagged n y)) ≡ invalid
  extra-tag = refl
  duplicate : run (pair (row ((key , leaf x) ∷ (key , leaf y) ∷ [])) (one key (leaf y))) ≡ invalid
  duplicate = refl
  unwrapped : run (pair (tagged n x) (leaf y)) ≡ invalid
  unwrapped = refl

  types : Nat → Frame → Attempt (Maybe Frame)
  types k d = andThen (Open.derive base 0 kind 0 d k) λ p → done (Open.Plan.types p)
  empty : types 0 (row []) ≡ done nothing
  empty = refl
  no-child : types 0 (pair (row []) (one key (leaf (var 1)))) ≡ done nothing
  no-child = refl
  duplicate-declaration : types 0 (row ((key , leaf (var 0)) ∷ (key , leaf (var 1)) ∷ [])) ≡ invalid
  duplicate-declaration = refl
  -- The only participating outer component has two children of its own.
  nested = pair (pair (leaf (var 0)) (leaf (var 1))) (row [])
  nested-bundle : types 0 nested ≡ done (expected (var 2) (var 1) (var 0))
  nested-bundle = refl
  -- Original path and answer path for each selected position.
  routes : (a : Frame) → Attempt (List (Search.PathPair base 0 kind 0 a))
  routes a = andThen (Open.derive base 0 kind 0 a 0) λ d → done (Search.table base 0 kind 0 a d)

  none : routes (one tag (leaf (var 1))) ≡ done []
  none = refl
  singleton : routes (one key (leaf (var 0))) ≡ done ((key ∷ [] , []) ∷ [])
  singleton = refl
  only-left : routes nested ≡ done
    (((left ∷ left ∷ []) , left ∷ []) ∷ ((left ∷ right ∷ []) , right ∷ []) ∷ [])
  only-left = refl

  -- The tag contributes nothing. Both keys repeat below the left field.
  mixed : Frame
  mixed = row ((tag , leaf (var 1)) ∷ (left , one key (pair (leaf (var 1)) (leaf (var 2)))) ∷
               (right , one key (leaf (var 3))) ∷ [])
  repeated-keys : routes mixed ≡ done
    (((left ∷ key ∷ left ∷ []) , left ∷ left ∷ []) ∷
     ((left ∷ key ∷ right ∷ []) , left ∷ right ∷ []) ∷
     ((right ∷ key ∷ []) , right ∷ []) ∷ [])
  repeated-keys = refl

  negative : types 0 (one key (leaf (Pi (var 0) (var 1)))) ≡ invalid
  negative = refl
  reduced = one key (leaf (App (Lam (U 0) (U 0) (var 0)) (var 0)))
  stopped : types 0 reduced ≡ pending
  stopped = refl
  one-child : types 1 reduced ≡ done (just (leaf (App (var 1) (var 0))))
  one-child = refl

module Indexed where
  -- N : U 0, D : N → U 0. The left record supplies the index of the right child.
  base = param (param nil (U 0)) (Pi (var 0) (U 0))
  ix = bind (var 1) kind
  fields = pair (one tag (leaf (var 1))) (one key (leaf (App (var 1) (var 0))))
  module B = Open base 0 ix 0 fields
  withMotive = param base B.motive
  at-index : Term → Term → Term → Term
  at-index f i d = App (App f i) d
  recType : Nat → Term
  recType i = Pi (var i) (Pi (App (var i) (var 0)) (at-index (var i) (var 1) (var 0)))

  -- In the client, newest first: rec, d : D x, y, x, M, D, N.
  inputs = param (param (param withMotive (var 2)) (var 3)) (App (var 3) (var 1))
  Δ = param inputs (recType 5)
  tail = var 4 ∷ var 5 ∷ var 6 ∷ []
  run : Term → Attempt (Maybe Frame)
  run i = andThen (B.check 0 Δ
    (row ((right , one key (leaf (var 1))) ∷ (left , one tag (leaf i)) ∷ []))
    tail (var 0)) λ a → done (B.Instance.Applied.terms a)

  at-x : run (var 3) ≡ done (just (leaf (at-index (var 0) (var 3) (var 1))))
  at-x = refl
  at-root : andThen (run (var 3)) (λ ts → done (select ts [])) ≡
            done (just (at-index (var 0) (var 3) (var 1)))
  at-root = refl
  at-y : run (var 2) ≡ invalid
  at-y = refl

  -- Assume index : F → N and read : (r : F) → D (index r). Keep the receiver opaque.
  carrier = param withMotive (U 0)
  index = param carrier (Pi (var 0) (var 4))
  read = param index (Pi (var 1) (App (var 4) (App (var 1) (var 0))))
  -- Newest first: rec, s, r, read, index, F, M, D, N.
  receivers = param (param (param read (var 2)) (var 3)) (recType 7)
  use : Term → Attempt (Maybe Frame)
  use r = andThen (B.check 0 receivers (pair (one tag (leaf (App (var 4) r)))
    (one key (leaf (App (var 3) (var 2))))) (var 6 ∷ var 7 ∷ var 8 ∷ []) (var 0)) λ a →
    done (B.Instance.Applied.terms a)
  same-receiver : use (var 2) ≡ done (just (leaf
    (at-index (var 0) (App (var 4) (var 2)) (App (var 3) (var 2)))))
  same-receiver = refl
  other-receiver : use (var 1) ≡ invalid
  other-receiver = refl

  -- Replace the right child by a callback selecting a child at each index.
  chooser = pair (row []) (one key (leaf (Pi (var 1) (App (var 1) (var 0)))))
  module C = Open base 0 ix 0 chooser
  caller = param (param withMotive (Pi (var 2) (App (var 2) (var 0)))) (recType 3)
  invoke : Frame → Attempt (Maybe Frame)
  invoke v = andThen (C.check 0 caller v (var 2 ∷ var 3 ∷ var 4 ∷ []) (var 0)) λ a →
    done (C.Instance.Applied.terms a)
  under : Nat → Term
  under i = at-index (var i) (var 0) (App (var 2) (var 0))
  supply = one key (leaf (var 1))
  callback : invoke (pair (row []) supply) ≡ done (just (leaf (Lam (var 4) (under 3) (under 1))))
  callback = refl
  missing-empty : invoke (one right supply) ≡ invalid
  missing-empty = refl

  -- Both rows use tag and key. Each child depends on its own row's tag.
  tagged : Term → Term → Frame
  tagged n d = row ((tag , leaf n) ∷ (key , leaf d) ∷ [])
  two = pair (tagged (var 1) (App (var 1) (var 0)))
             (tagged (var 3) (App (var 3) (var 0)))
  module Both = Open base 0 ix 0 two
  -- Newest first: rec, e : D y, d : D x, y, x, M, D, N.
  twoInputs = param (param inputs (App (var 4) (var 1))) (recType 6)
  both-rows : Term → Attempt (Maybe Frame)
  both-rows i = andThen (Both.check 0 twoInputs (pair (tagged (var 4) (var 2)) (tagged i (var 1)))
    (var 5 ∷ var 6 ∷ var 7 ∷ []) (var 0)) λ a → done (Both.Instance.Applied.terms a)
  separate : both-rows (var 3) ≡ done (just (pair (leaf (at-index (var 0) (var 4) (var 2)))
                                          (leaf (at-index (var 0) (var 3) (var 1)))))
  separate = refl
  wrong-row : both-rows (var 4) ≡ invalid
  wrong-row = refl

module Uniform where
  -- Newest first: tag, D : N → N → U 0, zero, N. Only the tag is uniform.
  open import FamilyConstructors using (module RecordedParameters)
  open RecordedParameters using (tagScope; at)
  ix = bind (var 3) kind
  types : Nat → Attempt (Maybe Frame)
  types p = andThen (Open.derive tagScope 1 ix 0 (one key (leaf (at 1 p 2))) 0) λ d →
    done (Open.Plan.types d)
  keep-tag : types 0 ≡ done (just (leaf (App (App (var 1) (var 4)) (var 0))))
  keep-tag = refl
  changed-tag : types 2 ≡ invalid
  changed-tag = refl

-- The path to the right answer ends before the projection on Stats.
module RecordResult where
  open import Agda.Builtin.Nat using (_+_)
  open PositiveFields.PairTree using (Tree; end; join; module Elim)

  record Stats : Set where
    constructor count
    field leaves : Nat
  open Stats

  module Count = Elim (λ _ → Stats) (count 1)
  open Count.Hypotheses

  stats : Tree → Stats
  stats = Count.elim (λ _ ih → count (leaves (onLeft ih) + leaves (onRight ih)))

  three : leaves (stats (join end (join end end))) ≡ 3
  three = refl
