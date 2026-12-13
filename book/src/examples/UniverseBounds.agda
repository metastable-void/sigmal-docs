{-# OPTIONS --safe --without-K --no-cumulativity #-}

module UniverseBounds where

open import Agda.Primitive using (Level; lzero; lsuc; Setω)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

fixed : Set₁
fixed = Nat → Set

-- A constant codomain keeps its universe even at an empty domain.
data Void : Set where

EmptyDomain : Set₂
EmptyDomain = Void → Set₁

choose-vacuously : EmptyDomain
choose-vacuously ()

genericIdentity : Setω
genericIdentity = (u : Level) (A : Set u) → A → A

omegaUniverse : Setω₁
omegaUniverse = Setω

data _≤_ : Nat → Nat → Set where
  zero≤ : {n : Nat} → zero ≤ n
  suc≤  : {m n : Nat} → m ≤ n → suc m ≤ suc n

data Empty : Set where

aboveSelf : (n : Nat) → suc n ≤ n → Empty
aboveSelf zero ()
aboveSelf (suc n) (suc≤ p) = aboveSelf n p

level : Bool → Nat → Nat
level true  n = zero
level false n = n

Bound : Bool → Nat → Set
Bound b k = (n : Nat) → suc (level b n) ≤ k

oneBoundsTrue : Bound true 1
oneBoundsTrue n = suc≤ zero≤

oneIsLeast : (k : Nat) → Bound true k → 1 ≤ k
oneIsLeast k bound = bound zero

falseHasNoFiniteBound : (k : Nat) → Bound false k → Empty
falseHasNoFiniteBound k bound = aboveSelf k (bound k)

asLevel : Nat → Level
asLevel zero = lzero
asLevel (suc n) = lsuc (asLevel n)

module ProductMaximum where
  open import Agda.Primitive using (_⊔_)
  open import LevelModel using (max)

  closed : Set (asLevel (max 0 1))
  closed = Nat → Set

  independent : (u v : Nat) → Set (asLevel u) → Set (asLevel v) →
                Set (asLevel u ⊔ asLevel v)
  independent u v A B = A → B

  same : (u : Nat) → Set (asLevel u) → Set (asLevel u)
  same u A = independent u u A A

  higher : (u : Nat) → Set (asLevel u) → Set (asLevel (suc u))
  higher u A = independent u (suc u) A (Set (asLevel u))

module OpenMotive where
  caseAt : (u : Nat) (P : Bool → Set (asLevel u)) →
           P false → P true → (b : Bool) → P b
  caseAt u P onFalse onTrue false = onFalse
  caseAt u P onFalse onTrue true  = onTrue

  pick : (u : Nat) (A B : Set (asLevel u)) → Bool → Set (asLevel u)
  pick u A B = caseAt (suc u) (λ _ → Set (asLevel u)) A B

  select : (u : Nat) (A B : Set (asLevel u)) → A → B → (b : Bool) → pick u A B b
  select u A B = caseAt u (pick u A B)

  atFalse : ∀ u (A B : Set (asLevel u)) (x : A) (y : B) → select u A B x y false ≡ x
  atFalse u A B x y = refl

  atTrue : ∀ u (A B : Set (asLevel u)) (x : A) (y : B) → select u A B x y true ≡ y
  atTrue u A B x y = refl

  small-value : select 0 Nat Bool 7 true false ≡ 7
  small-value = refl

  small-type : select 1 Set Set Nat Bool true ≡ Bool
  small-type = refl

  open import DependentReductions using (Vec; nil; cons; module VectorElimination)

  module OnVector (u : Nat) (P : (n : Nat) → Vec Bool n → Set (asLevel u))
                  (base : P 0 nil)
                  (step : (n : Nat) (x : Bool) (xs : Vec Bool n) →
                          P n xs → P (suc n) (cons n x xs)) where
    open VectorElimination Bool P base step using (elim)

    singleton : elim 1 (cons 0 true nil) ≡ step 0 true nil base
    singleton = refl

-- Explicit crossing from level zero to one.
data Lift01 (A : Set) : Set₁ where
  up01 : A → Lift01 A

down01 : ∀ {A} → Lift01 A → A
down01 (up01 x) = x

down-after-up : ∀ {A} (x : A) → down01 (up01 x) ≡ x
down-after-up x = refl

up-after-down : ∀ {A} (y : Lift01 A) → up01 (down01 y) ≡ y
up-after-down (up01 x) = refl

data Lift12 (A : Set₁) : Set₂ where
  up12 : A → Lift12 A

down12 : ∀ {A} → Lift12 A → A
down12 (up12 x) = x

storedCarrier : Lift12 Set
storedCarrier = up12 Nat

seven : down12 storedCarrier
seven = 7

record Packet : Setω where
  field
    n       : Nat
    Carrier : Set (asLevel n)
    item    : Carrier

open Packet

small : Packet
small = record { n = 0; Carrier = Nat; item = 7 }

large : Packet
large = record { n = 1; Carrier = Set; item = Nat }

unpack : (p : Packet) → Carrier p
unpack p = item p

packType : (k : Nat) → Set (asLevel k) → Packet
packType k A = record { n = suc k; Carrier = Set (asLevel k); item = A }

module ReadAs where
  data EqAt (u : Nat) (A : Set (asLevel u)) (x : A) : A → Set (asLevel u) where
    same : EqAt u A x x

  readAs : (p : Packet) (T : Set (asLevel (n p))) →
           EqAt (suc (n p)) (Set (asLevel (n p))) (Carrier p) T → T
  readAs p .(Carrier p) same = item p

  original : (p : Packet) → readAs p (Carrier p) same ≡ item p
  original p = refl

  number : readAs small Nat same ≡ 7
  number = refl

  type : readAs (packType 0 Nat) Set same ≡ Nat
  type = refl

recover-type : (k : Nat) (A : Set (asLevel k)) → item (packType k A) ≡ A
recover-type k A = refl

-- A closed choice of type argument works for every proposed finite bound.
above : Nat → Packet
above k = packType (suc k) (Set (asLevel k))

above-bound : (k : Nat) → n (above k) ≤ k → Empty
above-bound zero ()
above-bound (suc k) (suc≤ p) = above-bound k p

slowZero : Nat → Nat
slowZero zero = zero
slowZero (suc n) = slowZero n

everyZero : (n : Nat) → slowZero n ≡ zero
everyZero zero = refl
everyZero (suc n) = everyZero n

oneBoundsSlow : (n : Nat) → suc (slowZero n) ≤ 1
oneBoundsSlow n rewrite everyZero n = suc≤ zero≤

oneIsLeastForSlow : (k : Nat) → ((n : Nat) → suc (slowZero n) ≤ k) → 1 ≤ k
oneIsLeastForSlow k bound = bound zero

readSmall : unpack small ≡ 7
readSmall = refl

readLarge : unpack large
readLarge = 7

choose : Bool → Nat
choose true = 0
choose false = 3

fourBounds : (b : Bool) → suc (choose b) ≤ 4
fourBounds true = suc≤ zero≤
fourBounds false = suc≤ (suc≤ (suc≤ (suc≤ zero≤)))

fourIsLeast : (k : Nat) → ((b : Bool) → suc (choose b) ≤ k) → 4 ≤ k
fourIsLeast k bound = bound false

module EnumApplication (g : (b : Bool) → Set (asLevel (choose b))) where
  first : Set
  first = g true

  second : Set₃
  second = g false

idAt : (u : Nat) (A : Set (asLevel u)) → A → A
idAt u A x = x

module ImportedIdentity where
  record API : Setω where
    field id : (u : Nat) (A : Set (asLevel u)) → A → A

  module Client (api : API) where
    open API api

    number : Nat
    number = id 0 Nat 3

    selected : Set
    selected = id 1 Set Nat

    again : selected → selected
    again = id 0 selected

  provider : API
  provider = record { id = idAt }

  open Client provider

  answer : selected
  answer = number

  at-zero : number ≡ 3
  at-zero = refl

  at-one : selected ≡ Nat
  at-one = refl

  reuses-result : again answer ≡ 3
  reuses-result = refl

-- A second unary type can supply a finite level through an explicit conversion.
module CountedLevel where
  data Ticks : Set where
    start : Ticks
    step : Ticks → Ticks

  count : Ticks → Nat
  count start = zero
  count (step t) = suc (count t)

  two = step (step start)

  selected : Set₁
  selected = idAt (count two) Set₁ Set

  selected-is-small-universe : selected ≡ Set
  selected-is-small-universe = refl

forward : (p : Packet) → Carrier p
forward p = idAt (n p) (Carrier p) (item p)

forwardSmall : forward small ≡ 7
forwardSmall = refl

readSelected : (p : Packet) → Carrier p
readSelected p =
  let x = item p
      T = Carrier p
      k = n p
  in idAt k T x

selectedItem : (p : Packet) → readSelected p ≡ item p
selectedItem p = refl

flag : Packet
flag = record { n = 0; Carrier = Bool; item = true }

readAtFlagLevel : idAt (n flag) (Carrier small) (item small) ≡ 7
readAtFlagLevel = refl

record Grid (f : Nat → Nat → Nat) : Setω where
  field
    row column : Nat
    Cell : Set (asLevel (f row column))
    cell : Cell

byRow : Grid (λ i j → i)
byRow = record { row = 0; column = 1; Cell = Nat; cell = 7 }

readByRow : Grid.cell byRow ≡ 7
readByRow = refl

Upper₂ : (Nat → Nat → Nat) → Nat → Set
Upper₂ f k = (i j : Nat) → suc (f i j) ≤ k

swapBound : (f : Nat → Nat → Nat) (k : Nat) →
            Upper₂ f k → Upper₂ (λ i j → f j i) k
swapBound f k bound i j = bound j i

-- A comparison of independent selectors may permute their positions.
-- Each position keeps its own checked domain and value.
module JointBounds where
  open import Agda.Builtin.List using (List; []; _∷_)
  open import Agda.Builtin.Sigma using (Σ; _,_)
  open import Agda.Builtin.Unit using (⊤; tt)

  Values : List Set → Set
  Values [] = ⊤
  Values (A ∷ rest) = Σ A (λ _ → Values rest)

  data Reorder : List Set → List Set → Set₁ where
    same : ∀ {xs} → Reorder xs xs
    keep : ∀ {A xs ys} → Reorder xs ys → Reorder (A ∷ xs) (A ∷ ys)
    swap : ∀ {A B xs} → Reorder (A ∷ B ∷ xs) (B ∷ A ∷ xs)
    compose : ∀ {xs ys zs} → Reorder xs ys → Reorder ys zs → Reorder xs zs

  permute : ∀ {xs ys} → Reorder xs ys → Values xs → Values ys
  permute same args = args
  permute (keep p) (a , args) = a , permute p args
  permute swap (a , b , args) = b , a , args
  permute (compose p q) args = permute q (permute p args)

  inverse : ∀ {xs ys} → Reorder xs ys → Reorder ys xs
  inverse same = same
  inverse (keep p) = keep (inverse p)
  inverse swap = swap
  inverse (compose p q) = compose (inverse q) (inverse p)

  roundTrip : ∀ {xs ys} (p : Reorder xs ys) args → permute (inverse p) (permute p args) ≡ args
  roundTrip same args = refl
  roundTrip (keep p) (a , args) rewrite roundTrip p args = refl
  roundTrip swap (a , b , args) = refl
  roundTrip (compose p q) args rewrite roundTrip q (permute p args) = roundTrip p args

  Upper : ∀ {xs} → (Values xs → Nat) → Nat → Set
  Upper {xs} level k = (args : Values xs) → level args ≤ k

  replay : ∀ {xs ys} (p : Reorder xs ys) (level : Values xs → Nat) k →
           Upper {xs} level k → Upper {ys} (λ ys → level (permute (inverse p) ys)) k
  replay p level k bounded args = bounded (permute (inverse p) args)

  recover : ∀ {xs ys} (p : Reorder xs ys) (level : Values xs → Nat) k →
            Upper {ys} (λ ys → level (permute (inverse p) ys)) k → Upper {xs} level k
  recover p level k bounded args with bounded (permute p args)
  ... | result rewrite roundTrip p args = result

  -- To recover the bound after dropping a selector, supply one inhabitant.
  addUnused : ∀ {xs} (A : Set) (level : Values xs → Nat) k → Upper {xs} level k →
              Upper {A ∷ xs} (λ { (_ , args) → level args }) k
  addUnused A level k bounded (_ , args) = bounded args

  dropUnused : ∀ {xs A} (witness : A) (level : Values xs → Nat) k →
               Upper {A ∷ xs} (λ { (_ , args) → level args }) k → Upper {xs} level k
  dropUnused witness level k bounded args = bounded (witness , args)

  emptyUpper : Upper {Empty ∷ []} (λ _ → 1) 0
  emptyUpper (() , _)

  afterDroppingEmpty : Upper {[]} (λ _ → 1) 0 → Empty
  afterDroppingEmpty bound with bound tt
  ... | ()

  -- With row and column independent, gap 0 column attains every natural.
  gap : Nat → Nat → Nat
  gap zero column = column
  gap (suc row) zero = zero
  gap (suc row) (suc column) = gap row column

  diagonalZero : ∀ n → gap n n ≡ 0
  diagonalZero zero = refl
  diagonalZero (suc n) = diagonalZero n

  diagonalUpper : (n : Nat) → suc (gap n n) ≤ 1
  diagonalUpper n rewrite diagonalZero n = suc≤ zero≤

  diagonalLeast : ∀ k → ((n : Nat) → suc (gap n n) ≤ k) → 1 ≤ k
  diagonalLeast k bound = bound zero

  independentUnbounded : ∀ k → Upper₂ gap k → Empty
  independentUnbounded k bound = aboveSelf k (bound 0 k)

-- Here the level occurs in an ordinary result field as well as in the type of A.
record Report (u : Nat) (A : Set (asLevel u)) : Set (asLevel u) where
  constructor report-fields
  field
    levelSeen seed : Nat
    item : A

report : (seed u : Nat) (A : Set (asLevel u)) → A → Report u A
report seed u A x = report-fields u seed x

module ReportUses (seed : Nat) where
  first = report seed 0 Nat seed
  second = report seed 1 (Lift01 Nat) (up01 seed)

  same-first : Report.item first ≡ seed
  same-first = refl

  same-second : down01 (Report.item second) ≡ seed
  same-second = refl

  first-level : Report.levelSeen first ≡ 0
  first-level = refl

  second-level : Report.levelSeen second ≡ 1
  second-level = refl

  retains-seed : ∀ u (A : Set (asLevel u)) (x : A) → Report.seed (report seed u A x) ≡ seed
  retains-seed u A x = refl

  -- Two successive universes supply the type and value arguments at any n+2.
  observed-level : Nat → Nat
  observed-level n = Report.levelSeen
    (report seed (suc (suc n)) (Set (asLevel (suc n))) (Set (asLevel n)))

  exact-level : ∀ n → observed-level n ≡ suc (suc n)
  exact-level n = refl

  past-u64 : observed-level 0xfffffffffffffffe ≡ 0x10000000000000000
  past-u64 = exact-level 0xfffffffffffffffe

-- Agda classifies this declaration at Setω. The client tests exercise its codomain.
module ProductImport (F : Nat → Nat) where
  Family : Setω
  Family = (n : Nat) → Set (asLevel (F n))

  same-level = F

  read : (g : Family) (k : Nat) → Set (asLevel (same-level k))
  read g k = g k

module ProductClient where
  identityLevel : Nat → Nat
  identityLevel n = n

  zeroLevel : Nat → Nat
  zeroLevel _ = 0

  read-at-shared-zero : ProductImport.Family identityLevel → Set (asLevel (zeroLevel 0))
  read-at-shared-zero g = g 0

  different-at-one : identityLevel 1 ≡ zeroLevel 1 → Empty
  different-at-one ()

  independent-at-zero : ((F H : Nat → Nat) → F 0 ≡ H 0) → Empty
  independent-at-zero equate with equate identityLevel suc
  ... | ()

  -- The level functions coincide on any chosen finite prefix.
  open JointBounds using (gap)

  agrees-through : ∀ cutoff n → n ≤ cutoff → gap cutoff n ≡ zeroLevel n
  agrees-through zero zero zero≤ = refl
  agrees-through (suc cutoff) zero zero≤ = refl
  agrees-through (suc cutoff) (suc n) (suc≤ within) = agrees-through cutoff n within

  exceeds-every-bound : ∀ cutoff k → ((n : Nat) → suc (gap cutoff n) ≤ k) → Empty
  exceeds-every-bound zero k bound = aboveSelf k (bound k)
  exceeds-every-bound (suc cutoff) k bound = exceeds-every-bound cutoff k (λ n → bound (suc n))
