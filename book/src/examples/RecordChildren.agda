{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordChildren where

open import Agda.Builtin.Bool using (false; true)
open import Agda.Builtin.Maybe using (Maybe; nothing; just)
open import Agda.Builtin.Nat using (_+_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import FunctionTerms using (Nat; suc; Term; var; App; Pi; ren; liftS; inner; consSub; sub; Sub; List; []; _∷_;
                                 _≡_; refl; cong; sym; _∙_)
open import LocalUnfolding using (plusSuccessor; plusZero)
open import FunctionChecking using (yes; no; module ReplayEvidence)
open ReplayEvidence using (checked; Interface)
open import FunctionNormalization using (natEq; absurd; module WithBudget)
open import RecordFieldComparison using (contains; Attempt; done; invalid; decision; andThen)
open import FunctionConversion using (U; Both; both; Empty)
open import FunctionBinders using (Header; result; bind; bodyContext; bodyType; subHeader; underHeader; signature)
open import FunctionTyping using (Valid; Context; param; _⊢_∶_; Assigns; Formed; substitute)
open import ConstructorExport using (arity)
open import FamilyConstructors using (mapList)
open import ConstructorBranches using (rigid; module Scan)
open import FunctionChildren as F using (close; wrap; wrap-typed)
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

private
  seen-now : ∀ k seen → contains k (k ∷ seen) ≡ true
  seen-now k seen with natEq k k
  ... | yes _ = refl
  ... | no neq = absurd (neq refl)

  still-seen : ∀ k j seen → contains k seen ≡ true → contains k (j ∷ seen) ≡ true
  still-seen k j seen p with natEq k j
  ... | yes _ = refl
  ... | no _ = p

  fresh-key : ∀ {seen ts xs tail i k ks} → Aligned seen ts xs → (a : InRow ts tail i) →
              keys a ≡ k ∷ ks → contains k seen ≡ true → Empty
  fresh-key (take fresh _ _ _) (at p) refl eq rewrite fresh = conflict eq
    where
      conflict : false ≡ true → Empty
      conflict ()
  fresh-key {seen} {k = k} (take {k = j} _ _ _ rest) (later p) eq e =
    fresh-key rest p eq (still-seen k j seen e)

mutual
  same-path : ∀ {A v tail i j} → Match A v → (a : Position A tail i) (b : Position A tail j) →
              path a ≡ path b → i ≡ j
  same-path atom here here _ = refl
  same-path (fields ms) (inside a) (inside b) = same-keys ms a b

  same-keys : ∀ {seen ts xs tail i j} → Aligned seen ts xs → (a : InRow ts tail i) (b : InRow ts tail j) →
              keys a ≡ keys b → i ≡ j
  same-keys (take _ _ m _) (at a) (at b) e = same-path m a b (cancel e)
    where
      cancel : ∀ {k j : Nat} {xs ys} → k ∷ xs ≡ j ∷ ys → xs ≡ ys
      cancel refl = refl
  same-keys {seen} (take {k = k} _ _ _ ms) (at a) (later b) e = absurd (fresh-key ms b (sym e) (seen-now k seen))
  same-keys {seen} (take {k = k} _ _ _ ms) (later a) (at b) e = absurd (fresh-key ms a e (seen-now k seen))
  same-keys (take _ _ _ ms) (later a) (later b) = same-keys ms a b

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

-- Projection from a generated record literal follows the answer keys. The
-- empty path selects a leaf, including a single unwrapped hypothesis.
mutual
  lookup : ∀ {X : Set} → Tree X → List Nat → Maybe X
  lookup (leaf x) [] = just x
  lookup (leaf _) (_ ∷ _) = nothing
  lookup (row _) [] = nothing
  lookup (row xs) (k ∷ ks) = lookupOf xs k ks

  lookupOf : ∀ {X : Set} → List (Σ Nat (λ _ → Tree X)) → Nat → List Nat → Maybe X
  lookupOf [] k ks = nothing
  lookupOf ((j , x) ∷ xs) k ks with natEq k j
  ... | yes _ = lookup x ks
  ... | no _ = lookupOf xs k ks

select : ∀ {X : Set} → Maybe (Tree X) → List Nat → Maybe X
select nothing _ = nothing
select (just t) ks = lookup t ks

private
  mutual
    mapped : ∀ {X Y : Set} {x : X} (f : X → Y) t ks → lookup t ks ≡ just x →
             lookup (map f t) ks ≡ just (f x)
    mapped f (leaf _) [] refl = refl
    mapped f (row xs) (k ∷ ks) p = mappedOf f xs k ks p

    mappedOf : ∀ {X Y : Set} {x : X} (f : X → Y) xs k ks → lookupOf xs k ks ≡ just x →
               lookupOf (mapOf f xs) k ks ≡ just (f x)
    mappedOf f ((j , t) ∷ xs) k ks p with natEq k j
    ... | yes _ = mapped f t ks p
    ... | no _ = mappedOf f xs k ks p

select-map : ∀ {X Y : Set} {x : X} (f : X → Y) ts ks → select ts ks ≡ just x →
             select (apply f ts) ks ≡ just (f x)
select-map f (just t) ks p = mapped f t ks p

-- The type of each new selector sees the earlier selectors applied to the
-- same arguments and the same receiver. The receiver is the innermost binder.
record Selectors : Set where
  pattern
  constructor scope
  field
    context : Context
    args : Header
    prior : Sub

enter : Context → Header → Sub → Selectors
enter Δ args σ = scope Δ args (λ i → ren suc (F.inside args (σ i)))

declare : Header → Selectors → Selectors
declare (result _) s = s
declare (bind A more) (scope Δ args σ) =
  let Δ′ = param Δ (close args (Pi (bodyType args) (sub σ A)))
      up = λ i → var (suc i)
      args′ = subHeader up args
      older = liftS inner (underHeader up args)
      newest = App (ren suc (H.saturated args′ (var 0))) (var 0)
  in declare more (scope Δ′ args′ (consSub newest (λ i → sub older (σ i))))

-- Count later leaves in the same order as the selector declarations.
mutual
  slots : Sub → Frame → Header → Frame
  slots σ (leaf _) tail = leaf (σ (arity tail))
  slots σ (row ts) tail = row (slotsOf σ ts tail)

  slotsOf : Sub → List Entry → Header → List Entry
  slotsOf σ [] tail = []
  slotsOf σ ((k , B) ∷ ts) tail = (k , slots σ B (telescopeOf ts tail)) ∷ slotsOf σ ts tail

-- Even when two leaves have the same type, the chosen slot must lie at the
-- declared path. The path includes all enclosing record keys.
mutual
  slot-at : ∀ {w ks} σ A tail → Reaches w (slots σ A tail) ks →
            Σ Nat (λ i → Σ (Position A tail i) (λ p → Both (path p ≡ ks) (w ≡ σ i)))
  slot-at σ (leaf _) tail found = _ , here , both refl refl
  slot-at σ (row ts) tail p with slot-in σ ts tail p
  ... | i , pos , eq = i , inside pos , eq

  slot-in : ∀ {w ks} σ ts tail → Reaches w (row (slotsOf σ ts tail)) ks →
            Σ Nat (λ i → Σ (InRow ts tail i) (λ p → Both (keys p ≡ ks) (w ≡ σ i)))
  slot-in σ [] tail (via () _)
  slot-in σ ((_ , t) ∷ ts) tail (via first p) with slot-at σ t (telescopeOf ts tail) p
  ... | i , pos , both refl e = i , at pos , both refl e
  slot-in σ (_ ∷ ts) tail (via (skip r) p) with slot-in σ ts tail (via r p)
  ... | i , pos , eq = i , later pos , eq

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

  module Coverage (X : Set) (read : ∀ {i h} → S.Occurrence (var i) h → X) where
    -- Compare each leaf with the same observation on the checked field sequence.
    selected : ∀ {i} → S.Row i → List X
    selected S.empty = []
    selected (S.take (S.ordinary _ _ _) rest) = selected rest
    selected (S.take (S.recursive o) rest) = read o ∷ selected rest

    mutual
      leaves : Tree X → List X → List X
      leaves (leaf x) xs = x ∷ xs
      leaves (row fs) xs = leavesOf fs xs

      leavesOf : List (Σ Nat (λ _ → Tree X)) → List X → List X
      leavesOf [] xs = xs
      leavesOf ((_ , t) ∷ fs) xs = leaves t (leavesOf fs xs)

    list : Maybe (Tree X) → List X → List X
    list nothing xs = xs
    list (just t) xs = leaves t xs

    value : Hit → X
    value x = read (Hit.occurrence x)

    private
      emitted : Maybe (Tree Hit) → List X → List X
      emitted t = list (apply value t)

      fields-of : List (Σ Nat (λ _ → Tree Hit)) → List X → List X
      fields-of fs = leavesOf (mapOf value fs)

      grouped : ∀ fs is → emitted (group fs) is ≡ fields-of fs is
      grouped [] is = refl
      grouped (_ ∷ []) is = refl
      grouped (_ ∷ _ ∷ _) is = refl

      inserted : ∀ k t fs is → fields-of (insert k t fs) is ≡ emitted t (fields-of fs is)
      inserted k nothing fs is = refl
      inserted k (just t) fs is = refl

      -- The unvisited suffix supplies the rest of the list.
      account : ∀ {i Y} → (Y → List X → List X) → Both Y (S.Row i) → List X
      account visit (both t rest) = visit t (selected rest)

      mutual
        collect-all : ∀ B tail (enter : ∀ {i} → Position B tail i → Position A end-of-fields i) r →
                      account emitted (collect B tail enter r) ≡ selected r
        collect-all (leaf _) tail enter (S.take (S.ordinary _ _ _) rest) = refl
        collect-all (leaf _) tail enter (S.take (S.recursive _) rest) = refl
        collect-all (row ts) tail enter r
          with collectOf ts tail (λ p → enter (inside p)) r | collect-fields ts tail (λ p → enter (inside p)) r
        ... | both fs rest | eq = grouped fs (selected rest) ∙ eq

        collect-fields : ∀ ts tail (enter : ∀ {i} → InRow ts tail i → Position A end-of-fields i) r →
                         account fields-of (collectOf ts tail enter r) ≡ selected r
        collect-fields [] tail enter r = refl
        collect-fields ((k , B) ∷ ts) tail enter r
          with collect B (telescopeOf ts tail) (λ p → enter (at p)) r
             | collect-all B (telescopeOf ts tail) (λ p → enter (at p)) r
        ... | both t more | e with collectOf ts tail (λ p → enter (later p)) more
                                 | collect-fields ts tail (λ p → enter (later p)) more
        ...   | both fs rest | eq = inserted k t fs (selected rest) ∙ (cong (emitted t) eq ∙ e)

    coverage : ∀ r → list (apply value (children r)) [] ≡ selected r
    coverage r with collect A end-of-fields (λ p → p) r | collect-all A end-of-fields (λ p → p) r
    ... | both t S.empty | eq = eq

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

    module Indices = Coverage Nat (λ {i} _ → i)
    all-positions : Indices.list (apply Hit.i hits) [] ≡ Indices.selected selections
    all-positions = Indices.coverage selections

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

      module Answer (ks : List Nat) (x : Hit) (p : select hits ks ≡ just x) where
        value : select terms ks ≡ just (term x)
        value = select-map term hits ks p

        target : select targets ks ≡ just (sub σ (type x))
        target = select-map (λ y → sub σ (type y)) hits ks p

        -- Supply all argument values to the entire result before projecting.
        module At {Ω τ} (args : Assigns Δ Ω τ) where
          computes : select (apply (sub τ) terms) ks ≡ just (sub τ (term x))
          computes = select-map (sub τ) terms ks value

          result-type : select (apply (sub τ) targets) ks ≡ just (sub τ (sub σ (type x)))
          result-type = select-map (sub τ) targets ks target

          preserves : Ω ⊢ sub τ (term x) ∶ sub τ (sub σ (type x))
          preserves = substitute args (typed x)

      module Calls = Coverage Term (λ o → S.Occurrence.code o M σ r)

      -- Compare the generated calls with the ordinary branch checker.
      private
        direct : ∀ {i} (fs : S.Row i) b → H.apps b (Calls.selected fs) ≡ S.pass M fs σ r b
        direct S.empty b = refl
        direct (S.take (S.ordinary _ _ _) fs) b = direct fs b
        direct (S.take (S.recursive o) fs) b = direct fs (App b (S.Occurrence.code o M σ r))

      all-calls : ∀ b → H.apps b (Calls.list terms []) ≡ S.pass M selections σ r b
      all-calls b = cong (H.apps b) (Calls.coverage selections) ∙ direct selections b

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

  -- The selector variables are in the outer scope. Each takes the same
  -- arguments as f followed by the frame returned at those arguments.
  module Under (outer : Context) (header : Header) (vs : List Term) (client : Header) (f : Term) where
    declared = declare h (enter outer header (I.images vs))
    Δ = bodyContext (Selectors.context declared) client
    d = arity client
    args = subHeader (λ i → var (d + i)) (Selectors.args declared)
    body = bodyContext Δ args
    receiver = H.saturated args f
    project : Nat → Term
    project i = App (H.saturated args (var (d + i))) receiver
    values = slots project A end-of-fields

    -- Move the same outer assignment past the selectors, client and arguments.
    tail : Term → List Term
    tail m = F.inside args m ∷ mapList (λ t → F.inside args (ren (λ i → d + (n + i)) t)) vs

    record Projected (m r : Term) : Set where
      constructor projected
      field
        function : Interface Δ (signature args) f
        leaves : Instance body values (tail m) (F.inside args r)
      module Calls = Instance leaves
      module Results = Calls.Applied

      origin : ∀ x → Calls.σ (Hit.i x) ≡
                     App (H.saturated args (var (d + Hit.i x))) (H.saturated args f)
      origin x with slot-at project A end-of-fields (Calls.origin x)
      ... | i , p , both route e = e ∙ cong project (same-path Calls.layout p (Hit.position x) route)

      abstract-typed : ∀ {t T} → body ⊢ t ∶ T → Δ ⊢ wrap args T t ∶ close args T
      abstract-typed = wrap-typed args (Interface.contextOK function) (Interface.resultTerm function)

    run : ∀ k m r → Attempt (Projected m r)
    run k m r =
      andThen (decision (WithBudget.replay k Δ (signature args) f)) λ v →
      andThen (check k body values (tail m) (F.inside args r)) λ a → done (projected v a)
