{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordChildren where

open import Agda.Builtin.Bool using (false; true)
open import Agda.Builtin.Maybe using (Maybe; nothing; just)
open import Agda.Builtin.Nat using (_+_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import FunctionTerms using (Nat; suc; Term; var; sub; Sub; List; []; _∷_;
                                 _≡_; refl; cong; sym; _∙_)
open import LocalUnfolding using (plusSuccessor; plusZero)
open import FunctionChecking using (yes; no; module ReplayEvidence)
open ReplayEvidence using (checked)
open import FunctionNormalization using (natEq; module WithBudget)
open import RecordFieldComparison using (contains; Attempt; done; invalid; decision; andThen)
open import FunctionConversion using (U; Both; both)
open import FunctionBinders using (Header; result; bind; bodyContext; subHeader; signature)
open import FunctionTyping using (Valid; Context; param; _⊢_∶_; Assigns; Formed)
open import ConstructorExport using (arity)
open import ConstructorBranches using (rigid; module Scan)
import IndexedChildren as H
import InterfaceSubstitution as I
import EntryOrder

-- Leaves of a declaration see earlier leaves. Leaves of a literal all see the caller.
data Tree (X : Set) : Set where
  leaf : X → Tree X
  row : List (Σ Nat (λ _ → Tree X)) → Tree X

Frame = Tree Term
Entry = Σ Nat (λ _ → Frame)
open EntryOrder Entry

extract : ∀ k xs → Attempt (Σ Frame (λ v → Σ (List Entry) (Remove (k , v) xs)))
extract k [] = invalid
extract k ((j , v) ∷ xs) with natEq k j
... | yes refl = done (v , xs , first)
... | no _ = andThen (extract k xs) λ { (a , ys , p) → done (a , (j , v) ∷ ys , skip p) }

-- Empty records have no leaves, but still consume an entry of their own.
mutual
  data Match : Frame → Frame → Set where
    atom : ∀ {A v} → Match (leaf A) (leaf v)
    fields : ∀ {ts xs} → Aligned [] ts xs → Match (row ts) (row xs)

  data Aligned (seen : List Nat) : List Entry → List Entry → Set where
    end : Aligned seen [] []
    take : ∀ {k A v ts xs ys} → contains k seen ≡ false → Remove (k , v) xs ys →
           Match A v → Aligned (k ∷ seen) ts ys → Aligned seen ((k , A) ∷ ts) xs

mutual
  match : ∀ a b → Attempt (Match a b)
  match (leaf _) (leaf _) = done atom
  match (row ts) (row xs) = andThen (align [] ts xs) λ p → done (fields p)
  match _ _ = invalid

  align : ∀ seen ts xs → Attempt (Aligned seen ts xs)
  align seen [] [] = done end
  align seen [] (_ ∷ _) = invalid
  align seen ((k , A) ∷ ts) xs with contains k seen in eq
  ... | true = invalid
  ... | false = andThen (extract k xs) λ { (v , ys , p) →
    andThen (match A v) λ m →
    andThen (align (k ∷ seen) ts ys) λ ms → done (take eq p m ms) }

mutual
  telescope : Frame → Header → Header
  telescope (leaf A) tail = bind A tail
  telescope (row ts) tail = telescopeOf ts tail

  telescopeOf : List Entry → Header → Header
  telescopeOf [] tail = tail
  telescopeOf ((_ , A) ∷ ts) tail = telescope A (telescopeOf ts tail)

-- A substitution starts with the most recently opened leaf.
mutual
  images : ∀ {A v} → Match A v → List Term → List Term
  images (atom {v = v}) tail = v ∷ tail
  images (fields ms) tail = imagesOf ms tail

  imagesOf : ∀ {seen ts xs} → Aligned seen ts xs → List Term → List Term
  imagesOf end tail = tail
  imagesOf (take _ _ m ms) tail = imagesOf ms (images m tail)

-- A position records every containing key. Its index counts all later leaves.
mutual
  data Position : Frame → Header → Nat → Set where
    here : ∀ {A tail} → Position (leaf A) tail (arity tail)
    inside : ∀ {ts tail i} → InRow ts tail i → Position (row ts) tail i

  data InRow : List Entry → Header → Nat → Set where
    at : ∀ {k B ts tail i} → Position B (telescopeOf ts tail) i → InRow ((k , B) ∷ ts) tail i
    later : ∀ {x ts tail i} → InRow ts tail i → InRow (x ∷ ts) tail i

mutual
  path : ∀ {A tail i} → Position A tail i → List Nat
  path here = []
  path (inside pos) = keys pos

  keys : ∀ {ts tail i} → InRow ts tail i → List Nat
  keys (at {k} pos) = k ∷ path pos
  keys (later pos) = keys pos

data Reaches (w : Term) : Frame → List Nat → Set where
  found : Reaches w (leaf w) []
  via : ∀ {k v xs ys ks} → Remove (k , v) xs ys → Reaches w v ks → Reaches w (row xs) (k ∷ ks)

private
  put-back : ∀ {x xs ys w ks} → Remove x xs ys → Reaches w (row ys) ks → Reaches w (row xs) ks
  put-back r (via q p) with reinsert r q
  ... | _ , r′ = via r′ p

  After : Sub → Header → List Term → Set
  After σ tail vs = ∀ i → σ (arity tail + i) ≡ I.images vs i

  mutual
    past : ∀ {A v} (σ : Sub) (m : Match A v) tail vs → After σ tail (images m vs) →
           After σ (telescope A tail) vs
    past σ atom tail vs e i = cong σ (sym (plusSuccessor (arity tail) i)) ∙ e (suc i)
    past σ (fields ms) tail vs e = past-row σ ms tail vs e

    past-row : ∀ {seen ts xs} (σ : Sub) (ms : Aligned seen ts xs) tail vs →
               After σ tail (imagesOf ms vs) → After σ (telescopeOf ts tail) vs
    past-row σ end tail vs e = e
    past-row σ (take {ts = ts} _ _ m ms) tail vs e =
      past σ m (telescopeOf ts tail) vs (past-row σ ms tail (images m vs) e)

mutual
  trace : ∀ {A v tail i} (σ : Sub) (pos : Position A tail i) (m : Match A v) vs →
          After σ tail (images m vs) → Reaches (σ i) v (path pos)
  trace {tail = tail} σ here atom vs e rewrite cong σ (sym (plusZero (arity tail))) ∙ e 0 = found
  trace σ (inside pos) (fields ms) vs e = trace-row σ pos ms vs e

  trace-row : ∀ {seen ts xs tail i} (σ : Sub) (pos : InRow ts tail i) (ms : Aligned seen ts xs) vs →
              After σ tail (imagesOf ms vs) → Reaches (σ i) (row xs) (keys pos)
  trace-row {tail = tail} σ (at pos) (take _ r m ms) vs e =
    via r (trace σ pos m vs (past-row σ ms tail (images m vs) e))
  trace-row σ (later pos) (take _ r m ms) vs e = put-back r (trace-row σ pos ms (images m vs) e)

-- Collapse a single participating component only after grouping its own children.
group : ∀ {X : Set} → List (Σ Nat (λ _ → Tree X)) → Maybe (Tree X)
group [] = nothing
group ((_ , t) ∷ []) = just t
group ts@(_ ∷ _ ∷ _) = just (row ts)

insert : ∀ {X : Set} → Nat → Maybe (Tree X) → List (Σ Nat (λ _ → Tree X)) →
         List (Σ Nat (λ _ → Tree X))
insert k nothing xs = xs
insert k (just t) xs = (k , t) ∷ xs

mutual
  map : ∀ {X Y : Set} → (X → Y) → Tree X → Tree Y
  map f (leaf x) = leaf (f x)
  map f (row xs) = row (mapOf f xs)

  mapOf : ∀ {X Y : Set} → (X → Y) → List (Σ Nat (λ _ → Tree X)) → List (Σ Nat (λ _ → Tree Y))
  mapOf f [] = []
  mapOf f ((k , x) ∷ xs) = (k , map f x) ∷ mapOf f xs

apply : ∀ {X Y : Set} → (X → Y) → Maybe (Tree X) → Maybe (Tree Y)
apply f nothing = nothing
apply f (just t) = just (map f t)

-- The base ends in the family and its uniform parameters. Insert the motive
-- before the projection variables so the declared leaf types cannot use it.
module Open (base : Context) (p : Nat) (indices : Header) (j : Nat) (A : Frame) where
  motive = H.motiveTy indices (H.family p 0) j
  end-of-fields = result (U 0)
  h = telescope A end-of-fields
  n = arity h
  Γ = bodyContext (param base motive) (subHeader (λ i → var (suc i)) h)
  ix = subHeader (λ i → var ((n + 1) + i)) indices
  module S = Scan Γ p (n + 1) ix
  M = var n
  R = H.recTy ix S.T M
  record Hit : Set where
    constructor hit
    field
      {i} : Nat
      {codomain} : Header
      position : Position A end-of-fields i
      occurrence : S.Occurrence (var i) codomain
    route = path position

  mutual
    collect : ∀ B tail → (∀ {i} → Position B tail i → Position A end-of-fields i) →
              S.Row (arity (telescope B tail)) →
              Both (Maybe (Tree Hit)) (S.Row (arity tail))
    collect (leaf _) tail enter (S.take (S.ordinary _ _ _) rest) = both nothing rest
    collect (leaf _) tail enter (S.take (S.recursive o) rest) =
      both (just (leaf (hit (enter here) o))) rest
    collect (row ts) tail enter r with collectOf ts tail (λ p → enter (inside p)) r
    ... | both fs rest = both (group fs) rest

    collectOf : ∀ ts tail → (∀ {i} → InRow ts tail i → Position A end-of-fields i) →
                S.Row (arity (telescopeOf ts tail)) →
                Both (List (Σ Nat (λ _ → Tree Hit))) (S.Row (arity tail))
    collectOf [] tail enter r = both [] r
    collectOf ((k , B) ∷ ts) tail enter r
      with collect B (telescopeOf ts tail) (λ p → enter (at p)) r
    ... | both t more with collectOf ts tail (λ p → enter (later p)) more
    ...   | both fs rest = both (insert k t fs) rest

  children : S.Row n → Maybe (Tree Hit)
  children r with collect A end-of-fields (λ p → p) r
  ... | both ts S.empty = ts

  record Plan : Set where
    constructor plan
    field
      layout-ok : Σ Frame (Match A)
      valid : Valid Γ
      family-ok : Γ ⊢ S.T ∶ signature ix
      motive-ok : Γ ⊢ M ∶ H.motiveTy ix S.T j
      selections : S.Row n
    module Proof = S.Checked {j = j} valid family-ok motive-ok
    hits = children selections

    type : Hit → Term
    type x = S.Occurrence.goal (Hit.occurrence x) M

    formed : ∀ x → Formed Γ (type x)
    formed x = Proof.formed (Hit.occurrence x)

    types = apply type hits

    module Supply {Δ σ r} (a : Assigns Γ Δ σ) (g : Valid Δ) (rec : Δ ⊢ r ∶ sub σ R) where
      term : Hit → Term
      term x = S.Occurrence.code (Hit.occurrence x) M σ r

      typed : ∀ x → Δ ⊢ term x ∶ sub σ (type x)
      typed x = Proof.give (Hit.occurrence x) a g rec

      terms = apply term hits
      targets = apply (λ x → sub σ (type x)) hits

  prepare : ∀ {v} → Nat → Match A v → Attempt Plan
  prepare k layout with rigid (suc p) base
  ... | false = invalid
  ... | true =
    andThen (decision (WithBudget.replay k Γ (signature ix) S.T)) λ { (checked g _ t) →
    andThen (decision (WithBudget.replay k Γ (H.motiveTy ix S.T j) M)) λ { (checked _ _ m) →
    andThen (S.collect k g n) λ fs → done (plan (_ , layout) g t m fs) } }

  -- The declaration alone determines the grouping, even before a caller exists.
  derive : Nat → Attempt Plan
  derive k = andThen (match A A) (prepare k)

  record Instance (Δ : Context) (v : Frame) (tail : List Term) (r : Term) : Set where
    constructor instance′
    field
      source : Plan
      layout : Match A v
    σ = I.images (images layout tail)
    field
      valid : Valid Δ
      assignment : Assigns Γ Δ σ
      recursor : Δ ⊢ r ∶ sub σ R

    module Applied = Plan.Supply source assignment valid recursor

    origin : ∀ x → Reaches (σ (Hit.i x)) v (Hit.route x)
    origin x = trace σ (Hit.position x) layout tail (λ _ → refl)

  check : ∀ k Δ v tail r → Attempt (Instance Δ v tail r)
  check k Δ v tail r =
    andThen (match A v) λ m →
    andThen (prepare k m) λ d →
    let vs = images m tail
    in andThen (decision (WithBudget.replay k Δ (sub (I.images vs) R) r)) λ { (checked g _ rec) →
       andThen (I.Verify.check k g (Plan.valid d) vs) λ a → done (instance′ d m g a rec) }
