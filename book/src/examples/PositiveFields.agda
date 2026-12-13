{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module PositiveFields where

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import FunctionTerms using (_∙_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import FunctionChecking using (Decide; yes; no)
open import FunctionConversion using (Empty; Both; both)

-- A shape retains occurrences of this one self binder in normalized syntax.
-- A self application carries all its arguments. An external form carries
-- all subterms that could contain self. Natural numbers represent resolved keys.
mutual
  data Shape : Set where
    self external : Args → Shape
    pi : Shape → Shape → Shape
    row : Fields → Shape

  data Args : Set where
    noArgs : Args
    arg : Shape → Args → Args

  data Fields : Set where
    empty : Fields
    slot : Nat → Shape → Fields → Fields

data Mode : Set where
  absent positive : Mode

mutual
  Admits : Mode → Shape → Set
  Admits mode (self args) = SelfAllowed mode args
  Admits mode (external args) = FreeArgs args
  Admits mode (pi a b) = Both (Admits absent a) (Admits mode b)
  Admits mode (row fs) = AdmitsFields mode fs

  SelfAllowed : Mode → Args → Set
  SelfAllowed absent _ = Empty
  SelfAllowed positive args = FreeArgs args

  FreeArgs : Args → Set
  FreeArgs noArgs = ⊤
  FreeArgs (arg a rest) = Both (Admits absent a) (FreeArgs rest)

  AdmitsFields : Mode → Fields → Set
  AdmitsFields mode empty = ⊤
  AdmitsFields mode (slot _ a rest) = Both (Admits mode a) (AdmitsFields mode rest)

checkBoth : ∀ {A B} → Decide A → Decide B → Decide (Both A B)
checkBoth (no reject) _ = no (λ { (both a _) → reject a })
checkBoth (yes _) (no reject) = no (λ { (both _ b) → reject b })
checkBoth (yes a) (yes b) = yes (both a b)

mutual
  check : ∀ mode s → Decide (Admits mode s)
  check absent (self _) = no (λ ())
  check positive (self args) = checkArgs args
  check mode (external args) = checkArgs args
  check mode (pi a b) = checkBoth (check absent a) (check mode b)
  check mode (row fs) = checkFields mode fs

  checkArgs : ∀ args → Decide (FreeArgs args)
  checkArgs noArgs = yes tt
  checkArgs (arg a rest) = checkBoth (check absent a) (checkArgs rest)

  checkFields : ∀ mode fs → Decide (AdmitsFields mode fs)
  checkFields mode empty = yes tt
  checkFields mode (slot _ a rest) = checkBoth (check mode a) (checkFields mode rest)

-- Each route starts at the value in the constructor field. A bundle also
-- records the immediate keys used for the generated record of hypotheses.
mutual
  data Route : Set where
    child : Route
    argument : Route → Route
    project : Nat → Route → Route
    bundle : Routes → Route

  data Routes : Set where
    stop : Routes
    at : Nat → Route → Routes → Routes

under : (Route → Route) → Maybe Route → Maybe Route
under f nothing = nothing
under f (just r) = just (f r)

insert : Nat → Maybe Route → Routes → Routes
insert k nothing rest = rest
insert k (just r) rest = at k r rest

group : Routes → Maybe Route
group stop = nothing
group (at k r stop) = just (project k r)
group rs@(at _ _ (at _ _ _)) = just (bundle rs)

mutual
  children : (s : Shape) → Admits positive s → Maybe Route
  children (self _) _ = just child
  children (external _) _ = nothing
  children (pi _ b) (both _ cod) = under argument (children b cod)
  children (row fs) proof = group (fieldRoutes fs proof)

  fieldRoutes : (fs : Fields) → AdmitsFields positive fs → Routes
  fieldRoutes empty tt = stop
  fieldRoutes (slot k a rest) (both h t) = insert k (children a h) (fieldRoutes rest t)

-- Enumerate access paths, storing each path leaf first. The extra list
-- argument lets adjacent record fields append their paths in declaration order.
data Step : Set where
  apply : Step
  get : Nat → Step

Path = List Step
Paths = List Path

mutual
  routes : Route → Path → Paths → Paths
  routes child prefix tail = prefix ∷ tail
  routes (argument r) prefix tail = routes r (apply ∷ prefix) tail
  routes (project k r) prefix tail = routes r (get k ∷ prefix) tail
  routes (bundle rs) prefix tail = routesOfFields rs prefix tail

  routesOfFields : Routes → Path → Paths → Paths
  routesOfFields stop p t = t
  routesOfFields (at k r rest) p t = routes r (get k ∷ p) (routesOfFields rest p t)

optional : Maybe Route → Path → Paths → Paths
optional nothing p t = t
optional (just r) p t = routes r p t

mutual
  -- On admissible input, domains and application arguments are self-free.
  occurrences : Shape → Path → Paths → Paths
  occurrences (self _) p t = p ∷ t
  occurrences (external _) p t = t
  occurrences (pi _ b) p t = occurrences b (apply ∷ p) t
  occurrences (row fs) p t = fieldOccurrences fs p t

  fieldOccurrences : Fields → Path → Paths → Paths
  fieldOccurrences empty p t = t
  fieldOccurrences (slot k a rest) p t = occurrences a (get k ∷ p) (fieldOccurrences rest p t)

under-argument : ∀ r p t → optional (under argument r) p t ≡ optional r (apply ∷ p) t
under-argument nothing p t = refl
under-argument (just r) p t = refl

under-key : ∀ k r rs p t → routesOfFields (insert k r rs) p t ≡
            optional r (get k ∷ p) (routesOfFields rs p t)
under-key k nothing rs p t = refl
under-key k (just r) rs p t = refl

group-paths : ∀ rs p t → optional (group rs) p t ≡ routesOfFields rs p t
group-paths stop p t = refl
group-paths (at k r stop) p t = refl
group-paths (at k r (at j s rest)) p t = refl

mutual
  exact-paths : ∀ s (ok : Admits positive s) p t →
                optional (children s ok) p t ≡ occurrences s p t
  exact-paths (self _) ok p t = refl
  exact-paths (external _) ok p t = refl
  exact-paths (pi a b) (both dom cod) p t =
    under-argument (children b cod) p t ∙ exact-paths b cod (apply ∷ p) t
  exact-paths (row fs) ok p t = group-paths (fieldRoutes fs ok) p t ∙ exact-fields fs ok p t

  exact-fields : ∀ fs (ok : AdmitsFields positive fs) p t →
                 routesOfFields (fieldRoutes fs ok) p t ≡ fieldOccurrences fs p t
  exact-fields empty tt p t = refl
  exact-fields (slot k a rest) (both ok more) p t
    rewrite under-key k (children a ok) (fieldRoutes rest more) p t | exact-fields rest more p t =
    exact-paths a ok (get k ∷ p) (fieldOccurrences rest p t)

data Report : Set where
  invalid : Report
  valid : Maybe Route → Report

classify : Shape → Report
classify s with check positive s
... | yes proof = valid (children s proof)
... | no _ = invalid

ordinary recursive : Shape
ordinary = external noArgs
recursive = self noArgs

left right tag key : Nat
left = 1
right = 2
tag = 3
key = 4

leftBranch rightBranch frame : Shape
leftBranch = row (slot tag ordinary (slot key recursive empty))
rightBranch = row (slot key recursive empty)
frame = row (slot left leftBranch (slot right rightBranch empty))

paths : Routes
paths = at left (project key child) (at right (project key child) stop)

two-children : classify frame ≡ valid (just (bundle paths))
two-children = refl

function-of-two : classify (pi ordinary frame) ≡ valid (just (argument (bundle paths)))
function-of-two = refl

argument-projection-argument : classify (pi ordinary (row (slot key (pi ordinary recursive) empty))) ≡
              valid (just (argument (project key (argument child))))
argument-projection-argument = refl

no-hypothesis : classify (pi ordinary (row (slot tag ordinary empty))) ≡ valid nothing
no-hypothesis = refl

double-negative : classify (pi (pi recursive ordinary) ordinary) ≡ invalid
double-negative = refl

nested-family : classify (external (arg recursive noArgs)) ≡ invalid
nested-family = refl

-- W brand Payload is an application of a separate family.
wrapped : Shape → Shape
wrapped payload = external (arg ordinary (arg payload noArgs))

structural-child : classify rightBranch ≡ valid (just (project key child))
structural-child = refl

wrapped-child : classify (wrapped rightBranch) ≡ invalid
wrapped-child = refl

wrapped-metadata : classify (wrapped (row (slot tag ordinary empty))) ≡ valid nothing
wrapped-metadata = refl

recursive-index : classify (self (arg recursive noArgs)) ≡ invalid
recursive-index = refl

module PairTree where
  open import Agda.Builtin.Nat using (_+_)

  record Left (A : Set) : Set where
    pattern
    constructor tagged
    field label : Nat
          childValue : A

  record Right (A : Set) : Set where
    pattern
    constructor single
    field childValue : A

  record Frame (A : Set) : Set where
    pattern
    constructor frameOf
    field leftSide : Left A
          rightSide : Right A

  data Tree : Set where
    end : Tree
    branch : Frame Tree → Tree

  module Elim (P : Tree → Set) (base : P end) where
    record Hypotheses (f : Frame Tree) : Set where
      constructor hypotheses
      field onLeft : P (Left.childValue (Frame.leftSide f))
            onRight : P (Right.childValue (Frame.rightSide f))

    elim : ((f : Frame Tree) → Hypotheses f → P (branch f)) → (t : Tree) → P t
    elim step end = base
    elim step (branch f@(frameOf (tagged _ l) (single r))) =
      step f (hypotheses (elim step l) (elim step r))

  join : Tree → Tree → Tree
  join a b = branch (frameOf (tagged 0 a) (single b))

  module Score = Elim (λ _ → Nat) 1

  score : Tree → Nat
  score = Score.elim (λ _ ih → Score.Hypotheses.onLeft ih +
                               Score.Hypotheses.onLeft ih + Score.Hypotheses.onRight ih)

  deeper-on-left : score (join (join end end) end) ≡ 7
  deeper-on-left = refl

  deeper-on-right : score (join end (join end end)) ≡ 5
  deeper-on-right = refl

module SelectorTree where
  open import Agda.Primitive using (Level; lzero; lsuc)
  open import Agda.Builtin.Nat using (suc)

  -- The keys of B, x, choose are 0, 1, 2. The argument of self is u.
  selector = row (slot 0 ordinary (slot 1 ordinary
                 (slot 2 (pi ordinary (self (arg ordinary noArgs))) empty)))

  route : classify selector ≡ valid (just (project 2 (argument child)))
  route = refl

  record Frame (u : Level) (Child : Set (lsuc u)) : Set (lsuc u) where
    pattern
    constructor selection
    field B : Set u
          x : B
          choose : B → Child
  open Frame

  data Tree (u : Level) : Set (lsuc u) where
    leaf : Tree u
    step : Frame u (Tree u) → Tree u

  module Elim {u v} (P : Tree u → Set v) (base : P leaf)
              (branch : (r : Frame u (Tree u)) → ((b : B r) → P (choose r b)) → P (step r)) where
    elim : (t : Tree u) → P t
    elim leaf = base
    elim (step r@(selection _ _ select)) = branch r (λ b → elim (select b))

  tree : Tree lzero
  tree = step (selection Nat 7 (λ _ → leaf))

  follow : ∀ {u} → Tree u → Tree u
  follow {u} = Elim.elim (λ _ → Tree u) leaf (λ r _ → choose r (x r))

  result : follow tree ≡ leaf
  result = refl

  depth : ∀ {u} → Tree u → Nat
  depth = Elim.elim (λ _ → Nat) 0 (λ r ih → suc (ih (x r)))

  selected : ∀ {u} (r : Frame u (Tree u)) → depth (step r) ≡ suc (depth (choose r (x r)))
  selected (selection _ _ _) = refl

module TableTree where
  open import Agda.Primitive using (Level; lsuc)

  record Table (u : Level) : Set (lsuc u) where
    field
      S : Set u
      P : S → Set u

  module WithTable {u} (r : Table u) where
    open Table r

    data Tree : Set u where
      leaf : Tree
      branch : (s : S) → P s → (P s → Tree) → Tree

    module Elim {v} (M : Tree → Set v) (base : M leaf)
                (arm : (s : S) (x : P s) (choose : P s → Tree) →
                       ((y : P s) → M (choose y)) → M (branch s x choose)) where
      elim : (t : Tree) → M t
      elim leaf = base
      elim (branch s x choose) = arm s x choose (λ y → elim (choose y))

      step : ∀ s x choose → elim (branch s x choose) ≡
             arm s x choose (λ y → elim (choose y))
      step s x choose = refl

    follow : Tree → Tree
    follow t = Elim.elim (λ _ → Tree) t (λ _ x choose _ → choose x) t

    selected : ∀ s x choose → follow (branch s x choose) ≡ choose x
    selected s x choose = refl
