{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module NaturalCoverage where

open import DependentReductions using (N; zero; succ; succEq; _≡_; refl)

-- A hole stands for a well-typed residual natural-number expression.
data Index : Set where
  hole : N → Index
  z    : Index
  s    : Index → Index

value : (N → N) → Index → N
value env (hole i) = env i
value env z = zero
value env (s x) = succ (value env x)

data Clash : Index → Index → Set where
  zeroSucc : {y : Index} → Clash z (s y)
  succZero : {x : Index} → Clash (s x) z
  underSuc : {x y : Index} → Clash x y → Clash (s x) (s y)

data Maybe (A : Set) : Set where
  none : Maybe A
  some : A → Maybe A

search : (x y : Index) → Maybe (Clash x y)
search z (s y) = some zeroSucc
search (s x) z = some succZero
search (s x) (s y) with search x y
... | some p = some (underSuc p)
... | none = none
search _ _ = none

data Empty : Set where
data Unit : Set where
  unit : Unit

classify : N → Set
classify zero = Unit
classify (succ _) = Empty

transport : (F : N → Set) {x y : N} → x ≡ y → F x → F y
transport F refl v = v

sym : {x y : N} → x ≡ y → y ≡ x
sym refl = refl

pred : N → N
pred zero = zero
pred (succ n) = n

peel : {x y : N} → x ≡ y → pred x ≡ pred y
peel refl = refl

replay : {x y : Index} → Clash x y → (env : N → N) →
         value env x ≡ value env y → Empty
replay zeroSucc env e = transport classify e unit
replay succZero env e = transport classify (sym e) unit
replay (underSuc p) env e = replay p env (peel e)

-- Two equal outer constructors hide a contradiction at the third.
two : Index
two = s (s z)

threeMore : Index
threeMore = s (s (s (hole zero)))

findsClash : search two threeMore ≡ some (underSuc (underSuc zeroSucc))
findsClash = refl

-- Assigning zero to the residual would make the two indices equal.
stuck : search (s (hole zero)) (s z) ≡ none
stuck = refl

-- In the compiler d is fixed, so both sides of commute compute to
-- the same successor chain. Here d can also be a variable.
advance : N → N → N
advance zero n = n
advance (succ d) n = succ (advance d n)

commute : ∀ d n → advance d (succ n) ≡ succ (advance d n)
commute zero n = refl
commute (succ d) n = succEq (commute d n)

noLater : ∀ d n → n ≡ succ (advance d n) → Empty
noLater d zero e = transport classify e unit
noLater d (succ k) e =
  noLater d k (transport (λ x → k ≡ x) (commute d k) (peel e))

noNext : (n : N) → n ≡ succ n → Empty
noNext = noLater zero

fromEmpty : {A : Set} → Empty → A
fromEmpty ()

data Reading (n m : N) : Set where
  payload : N → Reading n m
  step    : n ≡ succ m → Reading n m

readSame : (n : N) → Reading n n → N
readSame n (payload x) = x
readSame n (step e) = fromEmpty (noNext n e)

payloadRoundTrip : (n : N) (w : Reading n n) → payload (readSame n w) ≡ w
payloadRoundTrip n (payload x) = refl
payloadRoundTrip n (step e) = fromEmpty (noNext n e)

reachableStep : (m : N) → Reading (succ m) m
reachableStep m = step refl

-- A repeated constructor index links two equations that are each
-- satisfiable in isolation.
module RepeatedIndex where
  data Reading₂ : N → N → Set where
    same : (k : N) → Reading₂ k k
    stored : (i j v : N) → Reading₂ i j

  connect-at : ∀ {k a b : N} → k ≡ a → k ≡ b → a ≡ b
  connect-at refl refl = refl

  eliminate : (P : (i j : N) → Reading₂ i j → Set) →
              (∀ k → P k k (same k)) →
              (∀ i j v → P i j (stored i j v)) →
              ∀ {i j} (w : Reading₂ i j) → P i j w
  eliminate P diagonal at-stored (same k) = diagonal k
  eliminate P diagonal at-stored (stored i j v) = at-stored i j v

  read-separated : ∀ x y → (x ≡ y → Empty) → Reading₂ x y → N
  read-separated x y apart w = eliminate motive diagonal at-stored w refl refl
    where
      motive : (i j : N) → Reading₂ i j → Set
      motive i j _ = i ≡ x → j ≡ y → N

      diagonal : ∀ k → motive k k (same k)
      diagonal k a b = fromEmpty (apart (connect-at a b))

      at-stored : ∀ i j v → motive i j (stored i j v)
      at-stored i j v _ _ = v

  read-later : ∀ d n v → read-separated n (succ (advance d n)) (noLater d n)
                           (stored n (succ (advance d n)) v) ≡ v
  read-later d n v = refl

  read-apart : ∀ {left right} → Clash left right → (env : N → N) →
               Reading₂ (value env left) (value env right) → N
  read-apart {left} {right} clash env =
    read-separated (value env left) (value env right) (replay clash env)

  read-concrete : ∀ n → read-apart {right = s (hole 0)} zeroSucc (λ _ → n) (stored 0 (succ n) 42) ≡ 42
  read-concrete n = refl

  read-deep : ∀ n → read-apart {right = threeMore} (underSuc (underSuc zeroSucc)) (λ _ → n)
                     (stored 2 (succ (succ (succ n))) 17) ≡ 17
  read-deep n = refl

  -- If the endpoints can coincide, the same constructor is reachable.
  reachable-same : ∀ n → Reading₂ n n
  reachable-same = same

  -- Two occurrences of k under different expressions need not agree.
  data Adjacent : N → N → Set where
    next : (k : N) → Adjacent k (succ k)

  reachable-next : Adjacent 0 1
  reachable-next = next 0

module EqualityProofs where
  J : ∀ {A : Set} (x : A) (P : (y : A) → x ≡ y → Set) →
      P x refl → (y : A) (p : x ≡ y) → P y p
  J x P branch .x refl = branch

  fixed : ∀ {A : Set} (x : A) → x ≡ x → N
  fixed x = J x (λ y p → N) 7 x

  fixed-at-refl : ∀ {A : Set} (x : A) → fixed x refl ≡ 7
  fixed-at-refl x = refl

  record Endpoint {A : Set} (x : A) : Set where
    constructor pack
    field
      y : A
      path : x ≡ y

  packed-equality : ∀ {A : Set} (x y : A) (q : x ≡ y) →
                    pack {x = x} y q ≡ pack x refl
  packed-equality x y q = J x (λ y q → pack y q ≡ pack x refl) refl y q

  Code : N → N → Set
  Code zero zero = Unit
  Code zero (succ n) = Empty
  Code (succ m) zero = Empty
  Code (succ m) (succ n) = Code m n

  base : ∀ m → Code m m
  base zero = unit
  base (succ m) = base m

  encode : ∀ m n → m ≡ n → Code m n
  encode m n p = transport (Code m) p (base m)

  decode : ∀ m n → Code m n → m ≡ n
  decode zero zero unit = refl
  decode zero (succ n) ()
  decode (succ m) zero ()
  decode (succ m) (succ n) c = succEq (decode m n c)

  map-eq : ∀ {A B : Set} (f : A → B) {a b} → a ≡ b → f a ≡ f b
  map-eq f refl = refl

  decode-base : ∀ m → decode m m (base m) ≡ refl
  decode-base zero = refl
  decode-base (succ m) = map-eq succEq (decode-base m)

  decode-encode : ∀ m n (p : m ≡ n) → decode m n (encode m n p) ≡ p
  decode-encode m .m refl = decode-base m

  unique-code : ∀ m n (a b : Code m n) → a ≡ b
  unique-code zero zero unit unit = refl
  unique-code zero (succ n) ()
  unique-code (succ m) zero ()
  unique-code (succ m) (succ n) = unique-code m n

  connect : ∀ {A : Set} {a b c d : A} → b ≡ a → b ≡ c → c ≡ d → a ≡ d
  connect refl refl refl = refl

  unique-nat-equality : ∀ m n (p q : m ≡ n) → p ≡ q
  unique-nat-equality m n p q = connect (decode-encode m n p)
    (map-eq (decode m n) (unique-code m n (encode m n p) (encode m n q)))
    (decode-encode m n q)

module FunctionIndex where
  data Mark (f : N → N) : N → Set where
    atZero : Mark f (f 0)
    atOne  : Mark f (f 1)

  eliminate : (f : N → N) (P : (k : N) → Mark f k → Set) →
              P (f 0) atZero → P (f 1) atOne → ∀ {k} (m : Mark f k) → P k m
  eliminate f P onZero onOne atZero = onZero
  eliminate f P onZero onOne atOne = onOne

  read : (f : N → N) → Mark f (f 0) → N
  read f = eliminate f (λ _ _ → N) 0 1

  constant : N → N
  constant _ = 0

  same-index-zero : read constant atZero ≡ 0
  same-index-zero = refl

  same-index-one : read constant atOne ≡ 1
  same-index-one = refl

  -- The omitted source arm still has a branch in the eliminator.
  read-apart : (f : N → N) → (f 1 ≡ f 0 → Empty) → Mark f (f 0) → N
  read-apart f apart m = eliminate f (λ k _ → k ≡ f 0 → N)
    (λ _ → 0) (λ e → fromEmpty (apart e)) m refl

  one-is-not-zero : 1 ≡ 0 → Empty
  one-is-not-zero e = noNext 0 (sym e)

  successor-case : read-apart succ (λ e → one-is-not-zero (peel e)) atZero ≡ 0
  successor-case = refl

  positive-flag : N → N
  positive-flag zero = 0
  positive-flag (succ _) = 1

  flag-case : read-apart positive-flag one-is-not-zero atZero ≡ 0
  flag-case = refl

  flag-collision : positive-flag 1 ≡ positive-flag 2
  flag-collision = refl

  -- Any proposed rule cancelling an arbitrary f would also cancel this constant.
  no-general-cancellation :
    ((f : N → N) → f 1 ≡ f 0 → 1 ≡ 0) → Empty
  no-general-cancellation cancel = one-is-not-zero (cancel constant refl)

-- A finite schedule can select a different child on each visit to fork.
-- The compiler stores one natural per position in this schedule.
module TreeCoverage where
  data Tree : Set where
    leaf : Tree
    fork : Tree → Tree → Tree

  data Side : Set where
    left right : Side

  pick : {A : Set} → Side → A → A → A
  pick left x y = x
  pick right x y = y

  module Walk (State : Set) (side : State → Side) (next : State → State) where
    rank : Tree → State → N
    rank leaf i = zero
    rank (fork x y) i = succ (pick (side i) (rank x (next i)) (rank y (next i)))

    data Path : N → State → Tree → State → Tree → Set where
      here : ∀ {i x} → Path zero i x i x
      down : ∀ {n i x y j t} → Path n (next i) (pick (side i) x y) j t →
             Path (succ n) i (fork x y) j t

    follows : ∀ {n i t j u} → Path n i t j u → rank t i ≡ advance n (rank u j)
    follows here = refl
    follows (down {i = i} p) with side i
    ... | left  = succEq (follows p)
    ... | right = succEq (follows p)

    apart : ∀ {n i t u} → Path (succ n) i t i u → u ≡ t → Empty
    apart {n} {i} {t} p refl = noLater n (rank t i) (follows p)

  swap : Side → Side
  swap left = right
  swap right = left

  open Walk Side (λ i → i) swap

  grow : Tree → Tree
  grow t = fork (fork leaf t) leaf

  change : ∀ t → t ≡ grow t → Empty
  change t = apart {i = left} (down (down here))

  data Change : Tree → Tree → Set where
    same : ∀ t → Change t t
    edited : ∀ t u → N → Change t u

  cost : ∀ {t u} → (t ≡ u → Empty) → Change t u → N
  cost different (same t) = fromEmpty (different refl)
  cost different (edited t u n) = n

  beta : ∀ t n → cost (change t) (edited t (grow t) n) ≡ n
  beta t n = refl
