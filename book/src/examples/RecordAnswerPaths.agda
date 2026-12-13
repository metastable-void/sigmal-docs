{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordAnswerPaths where

open import Agda.Builtin.Bool using (false)
open import Agda.Builtin.Sigma using (Σ; _,_; snd)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import FunctionTerms using (Nat; List; []; _∷_; _≡_; refl; cong; sym; _∙_; sub)
open import FunctionTyping using (Context; _⊢_∶_)
open import FunctionBinders using (Header)
open import FunctionConversion using (Both; both; Empty)
open import FunctionChecking using (yes; no)
open import FunctionNormalization using (natEq; absurd)
open import RecordFieldComparison using (contains)
open import ConstructorContexts using (cast)
open import IntegerConversions using (justValue)
open import SequenceLiterals using (module Lists)
open Lists using (_++_)
open import RecordChildren
open import RecordKeyReplay using (Member) renaming (here to front; later to back)

private
  Entries : Set → Set
  Entries X = List (Σ Nat (λ _ → Tree X))

  -- A field with several children still contributes one entry to its parent.
  step : ∀ {X} → Entries X → Nat → List Nat → List Nat
  step (_ ∷ []) k ks = ks
  step _ k ks = k ∷ ks

  grouped : ∀ {X} (fs : Entries X) k ks {x} → lookupOf fs k ks ≡ just x →
            select (group fs) (step fs k ks) ≡ just x
  grouped ((j , _) ∷ []) k ks p with natEq k j
  ... | yes _ = p
  ... | no _ with () ← p
  grouped (_ ∷ _ ∷ _) k ks p = p

  head : ∀ {X} k (t : Maybe (Tree X)) fs ks {x} → select t ks ≡ just x →
         lookupOf (insert k t fs) k ks ≡ just x
  head k (just t) fs ks p with natEq k k
  ... | yes _ = p
  ... | no neq = absurd (neq refl)

  skip : ∀ {X} j (t : Maybe (Tree X)) fs k ks {x} → (k ≡ j → Empty) →
         lookupOf fs k ks ≡ just x → lookupOf (insert j t fs) k ks ≡ just x
  skip j nothing fs k ks neq p = p
  skip j (just t) fs k ks neq p with natEq k j
  ... | yes eq = absurd (neq eq)
  ... | no _ = p

  -- A key in the suffix differs from every key already visited.
  earlier : ∀ {k j seen} → contains k (j ∷ seen) ≡ false → Both (k ≡ j → Empty) (contains k seen ≡ false)
  earlier {k} {j} p with natEq k j
  ... | yes _ with () ← p
  ... | no neq = both neq p

  -- Lookup stops at the answer even if its own type is a record.
  mutual
    stops : ∀ {X} (t : Tree X) ks k rest {x} → lookup t ks ≡ just x →
            lookup t (ks ++ (k ∷ rest)) ≡ nothing
    stops (leaf _) [] k rest eq = refl
    stops (row fs) (j ∷ ks) k rest eq = stops-in fs j ks k rest eq

    stops-in : ∀ {X} (fs : Entries X) j ks k rest {x} → lookupOf fs j ks ≡ just x →
               lookupOf fs j (ks ++ (k ∷ rest)) ≡ nothing
    stops-in ((l , t) ∷ fs) j ks k rest eq with natEq j l
    ... | yes _ = stops t ks k rest eq
    ... | no _ = stops-in fs j ks k rest eq

module Search (base : Context) (p : Nat) (ix : Header) (j : Nat) (A : Frame) where
  module B = Open base p ix j A
  open B using (Hit; hit; collect; collectOf; end-of-fields; Plan; module S; Instance)
  module Indices = B.Coverage Nat (λ {i} _ → i)

  record Answer (i : Nat) (t : Maybe (Tree Hit)) : Set where
    pattern
    constructor answer
    field
      hit-at : Hit
      position : Hit.i hit-at ≡ i
      route : List Nat
      reads : select t route ≡ just hit-at

  private
    record Field (i : Nat) (seen : List Nat) (fs : Entries Hit) : Set where
      pattern
      constructor field-at
      field
        hit-at : Hit
        position : Hit.i hit-at ≡ i
        key : Nat
        fresh : contains key seen ≡ false
        rest : List Nat
        reads : lookupOf fs key rest ≡ just hit-at

    -- A traversal consumes a prefix. The wanted leaf can still be in the suffix.
    data Result (i : Nat) (Y : Set) (xs : List Nat) : Set where
      got : Y → Result i Y xs
      more : Member i xs → Result i Y xs

    report : ∀ {n X} i → (X → Set) → Both X (S.Row n) → Set
    report i found-at (both t rest) = Result i (found-at t) (Indices.selected rest)

    mutual
      find : ∀ {i t} B tail → Match B t → (enter : ∀ {a} → Position B tail a → Position A end-of-fields a) →
             ∀ r → Member i (Indices.selected r) → report i (Answer i) (collect B tail enter r)
      find (leaf _) tail atom enter (S.take (S.ordinary _ _ _) rest) q = more q
      find (leaf _) tail atom enter (S.take (S.recursive o) rest) front =
        got (answer (hit (enter here) o) refl [] refl)
      find (leaf _) tail atom enter (S.take (S.recursive _) rest) (back q) = more q
      find (row ts) tail (fields ms) enter r q
        with collectOf ts tail (λ pos → enter (inside pos)) r
           | find-in ts tail ms (λ pos → enter (inside pos)) r q
      ... | both fs rest | got (field-at x e k _ ks eq) =
        got (answer x e (step fs k ks) (grouped fs k ks eq))
      ... | both fs rest | more u = more u

      find-in : ∀ {i seen xs} ts tail → Aligned seen ts xs →
                (enter : ∀ {a} → InRow ts tail a → Position A end-of-fields a) →
                ∀ r → Member i (Indices.selected r) → report i (Field i seen) (collectOf ts tail enter r)
      find-in [] tail end enter r q = more q
      find-in ((k , B) ∷ ts) tail (take fresh _ m ms) enter r q
        with collect B (telescopeOf ts tail) (λ pos → enter (at pos)) r
           | find B (telescopeOf ts tail) m (λ pos → enter (at pos)) r q
      ... | both t next | got (answer x e ks eq) with collectOf ts tail (λ pos → enter (later pos)) next
      ...   | both fs rest = got (field-at x e k fresh ks (head k t fs ks eq))
      find-in ((k , B) ∷ ts) tail (take fresh _ m ms) enter r q | both t next | more u
        with collectOf ts tail (λ pos → enter (later pos)) next
           | find-in ts tail ms (λ pos → enter (later pos)) next u
      ...   | both fs rest | more v = more v
      ...   | both fs rest | got (field-at x e l f ls eq) with earlier f
      ...     | both neq old = got (field-at x e l old ls (skip k t fs l ls neq eq))

  locate : (d : Plan) → ∀ {i} → Member i (Indices.selected (Plan.selections d)) → Answer i (Plan.hits d)
  locate d q with collect A end-of-fields (λ x → x) (Plan.selections d)
                | find A end-of-fields (snd (Plan.layout-ok d)) (λ x → x) (Plan.selections d) q
  ... | both ts S.empty | got a = a
  ... | both ts S.empty | more ()

  -- List both paths in declaration order for comparison with examples.
  PathPair = Σ (List Nat) (λ _ → List Nat)
  table : Plan → List PathPair
  table d = entries (Indices.selected (Plan.selections d)) (locate d)
    where
      entries : ∀ is → (∀ {i} → Member i is → Answer i (Plan.hits d)) → List PathPair
      entries [] get = []
      entries (_ ∷ is) get with get front
      ... | answer x _ ks _ = (Hit.route x , ks) ∷ entries is (λ q → get (back q))

  same-answer : ∀ {i l t} (x : Answer i t) (y : Answer l t) → Answer.route x ≡ Answer.route y → i ≡ l
  same-answer (answer x e ks eq) (answer y f .ks p) refl =
    sym e ∙ (cong Hit.i (justValue (sym eq ∙ p)) ∙ f)

  past-answer : ∀ {i t} (x : Answer i t) k rest → select t (Answer.route x ++ (k ∷ rest)) ≡ nothing
  past-answer {t = nothing} (answer _ _ _ ()) k rest
  past-answer {t = just t} (answer _ _ ks eq) k rest = stops t ks k rest eq

  -- Connect the selected position to the original data, result type and call.
  module Use {Δ v tail r} (a : Instance Δ v tail r) where
    module I = Instance a
    module At {i} (q : Member i (Indices.selected (Plan.selections I.source))) where
      open Answer (locate I.source q) public
      module ResultAt = I.Applied.Answer route hit-at reads

      source : Reaches (I.σ i) v (Hit.route hit-at)
      source = cast (λ j → Reaches (I.σ j) v (Hit.route hit-at)) position (I.origin hit-at)

      typed : Δ ⊢ I.Applied.term hit-at ∶ sub I.σ (Plan.type I.source hit-at)
      typed = I.Applied.typed hit-at
