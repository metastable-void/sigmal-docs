{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ProductExamples where

open import Agda.Builtin.List using ([]; _∷_)
open import FunctionTerms using (_≡_; refl)
open import FunctionConversion using (Empty; Both; both)
open import NaturalNormalForms using (Context; empty; extend; nat; _⇒_; here; there)
open import NaturalEvaluation using (Term; s; z; var)
import NaturalEvaluation as N
open import OpenNaturalConversion using (nfEq; accepts)
open import Agda.Builtin.Bool using (Bool; true; false)
open import NaturalConversion using (Map; cons; numeral; lift; terms; flip)
open import JointNaturalLevels using (Table; More; module Products; module Examples)
import JointNaturalLevels as J
import RecursiveLevels as R
import ProductClosure as Close
open import Agda.Builtin.Sigma using (fst; snd)
import LevelModel as L
open Examples using (F; i; j; mixed)
open import RecursiveLevels using (finite; omega; supNat; slowZero; slow)
open import ProductFormation
open import ProductClosure using (normal; single; joint; outer)
open import ProductTyping

private variable
  Γ : Context

-- A function returning the universe U (f i j) has codomain U (S (f i j)).
family : Table Γ → Ty Γ
family k = Π (Π (U (s k)))

implementation : Table Γ → Expr Γ
implementation k = lam (lam (type (U k)))

checks : (k : Table Γ) → [] ⊢ implementation k ∶ family k
checks k = intro (whole (s k)) (intro (row (s k))
  (cast (small (universe k)) (index (normal (s k)))))

module Client (k : Table Γ) (a b : Term Γ nat) where
  request = (Π (U (s k))) [ a ]
  firstCall : Consumer.Body (family k) request (app (ref 0) a)
  firstCall = call (given first (whole (s k))) a

  linked : [] ⊢ app (implementation k) a ∶ request
  linked = Consumer.apply firstCall (checks k)

  afterOne : [] ⊢ send (cons a var) (lam (type (U k))) ∶ request
  afterOne = beta linked

  cell = sub (lift terms (cons a var)) (U k) [ b ]
  output = sub (lift terms (cons a var)) (U (s k)) [ b ]

  afterTwo : [] ⊢ type cell ∶ output
  afterTwo = beta (call afterOne b)

-- The opaque function f also occurs in the first argument.
k : Table F
k = N.app (N.app (var (there (there here))) i) j

a : Term F nat
a = N.app (N.app (var here) (numeral 3)) z

module Open = Client k a z

supply : Table empty → Map Term F empty
supply t = cons (N.lam (N.lam t)) (λ ())

-- Replaying the very same open derivation gives different row levels.
left : Forms (sub (supply i) Open.request) (single (finite (numeral 5)))
left = specialize (supply i) (partial (s k) a)

right : Forms (sub (supply j) Open.request) (single omega)
right = specialize (supply j) (partial (s k) a)

-- The specialized function can take 3 directly. Its expected type
-- still mentions the application of the supplied projection.
reduced : [] ⊢ app (send (supply i) (implementation k)) (numeral 3) ∶ sub (supply i) Open.request
reduced = argument (substitute (supply i) Open.linked) (flip (normal _))

-- The products agree in level, but exchanging the two arguments
-- does not preserve the type of the exported function.
firstLevel : Forms (family (i {empty})) (single omega)
firstLevel = whole (s i)
secondLevel : Forms (family (j {empty})) (single omega)
secondLevel = whole (s j)

different : family (i {empty}) ≃ family j → Empty
different (product (product (index eq))) with nfEq eq
... | ()

wrongClaim : [] ⊢ implementation (i {empty}) ∶ family j → Empty
wrongClaim p = different (unique (checks i) p)

-- This table computes zero at i = 0 and returns j at i = 1.
module Zero = Client mixed z (numeral 3)
module One = Client mixed (s z) (numeral 3)

symbolic : Forms (family mixed) (joint (s (s mixed)))
symbolic = whole (s mixed)
finiteRow : Forms Zero.request (single (finite (numeral 2)))
finiteRow = partial (s mixed) z
infiniteRow : Forms One.request (single omega)
infiniteRow = partial (s mixed) (s z)

noGuess : Forms Zero.request (single omega) → Empty
noGuess p with exact finiteRow p
... | ()

-- After two calls the universe level of the returned type is concrete.
atZero : [] ⊢ type Zero.cell ∶ U (numeral 1)
atZero = cast Zero.afterTwo (index (flip (normal _)))
atOne : [] ⊢ type One.cell ∶ U (numeral 4)
atOne = cast One.afterTwo (index (flip (normal _)))

-- All diagonal entries have level 1. The row with first argument 0
-- has levels 1, 2, 3, ... . The joint binder cannot be dropped.
sparse : Table empty
sparse = N.recN j (N.lam (N.lam z)) i

offDiagonal : Forms (Π (Π (U sparse))) (joint Examples.sparse)
offDiagonal = whole sparse
firstRow : Forms ((Π (U sparse)) [ z ]) (single omega)
firstRow = partial sparse z

-- slowZero is zero at every numeral. Under a binder it stays neutral.
delayed = Π (U (slowZero {More empty} (var here)))

stuck : Forms delayed (single (supNat slow))
stuck = row (slowZero (var here))

cannotLower : ∀ {m} → Forms delayed (single (finite m)) → Empty
cannotLower p with exact stuck p
... | ()

noFiniteValue : ∀ {A} → [] ⊢ type delayed ∶ A → Empty
noFiniteValue (small p) = cannotLower p
noFiniteValue (cast p _) = noFiniteValue p

-- An unused first or middle argument leaves the same two live indices.
extra = Π (sub Products.shift (Π (Π (U k))))

unusedFirst : Forms extra (joint (s k))
unusedFirst = unused (whole k)

acceptExtra : fst (infer extra) ≡ joint (s k)
acceptExtra = refl

specializedUnused : Forms (sub (supply (numeral 7)) extra) (single (finite (numeral 8)))
specializedUnused = specialize (supply (numeral 7)) unusedFirst

middle : Table (More F)
middle = N.app (N.app (var (there (there (there here)))) (var (there (there here)))) j

unusedMiddle : Forms (Π (Π (Π (U middle)))) (joint (s k))
unusedMiddle = over (unused (row k))

-- The outer argument selects a constant table or the mixed table.
-- At zero the apparent bound is finite. Raising it cannot restore
-- the joint bound in the open context.
three : Table (More empty)
three = N.recN z (N.lam (N.lam (R.raise (R.raise (J.assign (λ ()) mixed)))))
         (var (there (there here)))

twoInside : Forms (Π (Π (U three))) (joint (s three))
twoInside = whole three

atZeroOnly : Close.probe (joint (s three)) ≡ single (finite (s z))
atZeroOnly = refl

allThree : Forms (Π (Π (Π (U three)))) (outer (joint (s three)))
allThree = over twoInside

whenZero : Forms (Π (Π (U three)) [ z ]) (single (finite (s z)))
whenZero = specialize (cons z var) twoInside

whenOne : Forms (Π (Π (U three)) [ s z ]) (joint (s mixed))
whenOne = specialize (cons (s z) var) twoInside

-- At m = 1 and i = 1 the entry at j = n needs level n + 1.
module Closed = Close.Meaning {empty} var

noFinite : ∀ n → Closed.Covers (L.fin n) (outer (joint (s three))) → L.⊥
noFinite n (Closed.all h) with h 1
... | Closed.pair bounds with bounds 1 n
...   | L.fin-fin p = L.tooLarge p

omegaCovers : Closed.Covers (L.omega+ 0) (outer (joint (s three)))
omegaCovers with Semantics.allEntries (L.omega+ 0) (λ ()) allThree
... | both _ fromEntries = fromEntries (λ m i j → L.fin-omega)

least : ∀ b → Closed.Covers b (outer (joint (s three))) → L.omega+ 0 L.⊑ b
least (L.fin n) h with noFinite n h
... | ()
least (L.omega+ _) _ = L.omega-omega L.z≤

-- Replay the open level for f m (f i j) after supplying f.
abstractIndex : Table (More F)
abstractIndex = N.app (N.app f m) (J.assign Products.shift k)
  where
  f : Term (More (More (More F))) (nat ⇒ nat ⇒ nat)
  f = var (there (there (there here)))
  m : Term (More (More (More F))) nat
  m = var (there (there here))

abstractThree = Π (Π (Π (U abstractIndex)))

beforeImport : Forms abstractThree (outer (joint (s abstractIndex)))
beforeImport = snd (infer abstractThree)

afterImport : Forms (sub (supply i) abstractThree) (single omega)
afterImport = specialize (supply i) beforeImport

afterConstant : Forms (sub (supply (numeral 7)) abstractThree) (single (finite (numeral 8)))
afterConstant = specialize (supply (numeral 7)) beforeImport

afterMixed : Forms (sub (supply mixed) abstractThree) (outer (joint (s three)))
afterMixed = specialize (supply mixed) beforeImport

-- Recheck the request in the context where the caller makes it.
openRequest : accepts (valueAt [] abstractThree (numeral 8)) ≡ false
openRequest = refl

constantType = sub (supply (numeral 7)) abstractThree

exactRequest : accepts (valueAt [] constantType (numeral 8)) ≡ true
exactRequest = refl

higherRequest : accepts (valueAt [] constantType (numeral 9)) ≡ false
higherRequest = refl

projectionRequest : accepts (valueAt [] (sub (supply i) abstractThree) (numeral 8)) ≡ false
projectionRequest = refl

delayedRequest : accepts (valueAt [] delayed (s z)) ≡ false
delayedRequest = refl

-- The caller supplies f i j = n while n is still a parameter.
parameter : Map Term F (More empty)
parameter = cons (N.lam (N.lam (var (there (there here))))) (λ ())

forwarded : accepts (valueAt [] (sub parameter abstractThree)
                     (N.app (N.lam (s (var here))) (var here))) ≡ true
forwarded = refl

-- A level-8 product fits a level-9 field but fails higherRequest above.
module Storage where
  tooSmall : accepts (store constantType (numeral 7)) ≡ false
  tooSmall = refl

  room : accepts (store constantType (numeral 9)) ≡ true
  room = refl

  depends : accepts (store (Π (U (var {Γ = More empty} here))) (numeral 9)) ≡ false
  depends = refl

  -- A finite first row cannot justify a bound on the entire table.
  firstOnly : accepts (store Zero.request (numeral 2)) ≡ true
  firstOnly = refl

  wholeTable : accepts (store (family mixed) (numeral 2)) ≡ false
  wholeTable = refl

  diagonal : accepts (store (Π (Π (U sparse))) (s z)) ≡ false
  diagonal = refl

  -- Even a provably constant index can be stuck under the last binder.
  staysSymbolic : accepts (store (Π (sub Products.shift delayed)) (s z)) ≡ false
  staysSymbolic = refl

  -- All three binders must preserve the reference to the caller's n.
  fromParameter = sub parameter abstractThree
  shared : accepts (store fromParameter (s (var here))) ≡ true
  shared = refl

  needsSuccessor : accepts (store fromParameter (var here)) ≡ false
  needsSuccessor = refl

  -- These indices refer to the caller's variables in different orders.
  fixedIndex = Π (Π (U (R.raise (R.raise k))))

  unchanged : accepts (store fixedIndex (s k)) ≡ true
  unchanged = refl

  swapped : accepts (store fixedIndex (s (J.transpose k))) ≡ false
  swapped = refl

  spare : accepts (store fixedIndex (s (s k))) ≡ true
  spare = refl

  wrongUniverse : accepts (valueAt [] fixedIndex (s (s k))) ≡ false
  wrongUniverse = refl

  -- Each new argument contributes to the next call to the unknown f.
  open import Agda.Builtin.Nat using (Nat; zero; suc)
  open import NaturalConversion using (walk; names)

  nest : Nat → Term Γ (nat ⇒ nat ⇒ nat) → Term Γ nat → Ty Γ
  nest zero f x = U x
  nest (suc n) f x = Π (nest n g (N.app (N.app g (var here)) (R.raise x)))
    where g = walk names there f

  ten : Ty F
  ten = nest 10 (var here) z

  openTen : accepts (valueAt [] ten (numeral 8)) ≡ false
  openTen = refl

  closedTen : accepts (valueAt [] (sub (supply (numeral 7)) ten) (numeral 8)) ≡ true
  closedTen = refl

-- T = (n : Nat) → U (F n). Check T : U 1 and, separately, g a : U k.
module Import where
  claim : R.Index Γ → Bool
  claim t = accepts (valueAt [] (Π (U t)) (s z))

  use : R.Index Γ → Term Γ nat → Term Γ nat → Bool
  use t a k = accepts (atUniverse (call g a) k)
    where
    g : (Π (U t) ∷ []) ⊢ ref 0 ∶ Π (U t)
    g = given first (row t)

  constant : claim {empty} z ≡ true
  constant = refl

  changed : claim {empty} (var here) ≡ false
  changed = refl

  original : use {empty} z z z ≡ true
  original = refl

  stillChecks : use {empty} (var here) z z ≡ true
  stillChecks = refl

  differentAtOne : use {empty} (var here) (s z) z ≡ false
  differentAtOne = refl

  unknown : R.Index (extend (extend empty (nat ⇒ nat)) (nat ⇒ nat))
  unknown = N.app (var (there here)) (var here)

  opaqueClaim : claim unknown ≡ false
  opaqueClaim = refl

  sameHead : use unknown z (N.app (var here) z) ≡ true
  sameHead = refl

  differentHead : use unknown z (N.app (var (there here)) z) ≡ false
  differentHead = refl

  open Consumer.Maximum using (CoversArrow; direct)

  fixedZero : Ty empty
  fixedZero = Π (U z)

  identityLevel : Ty empty
  identityLevel = Π (U (var here))

  -- The domain has level 1 and the requested result U 1 has level 2.
  two : ∀ b → Both (CoversArrow b var fixedZero (U (s z)) → L.fin 2 L.⊑ b)
                   (L.fin 2 L.⊑ b → CoversArrow b var fixedZero (U (s z)))
  two b = both (λ { (both _ (Closed.pair h)) → h })
    (λ h → both (Closed.pair (L.⊑-trans (L.fin-fin (L.s≤ L.z≤)) h)) (Closed.pair h))

  -- With the identity index the domain already has level ω.
  unbounded : ∀ b → Both (CoversArrow b var identityLevel (U (s z)) → L.omega+ 0 L.⊑ b)
                         (L.omega+ 0 L.⊑ b → CoversArrow b var identityLevel (U (s z)))
  unbounded b = both (λ { (both (Closed.pair h) _) → h })
    (λ h → both (Closed.pair h) (Closed.pair (L.⊑-trans L.fin-omega h)))

  fixedMismatch : use {empty} z z (s z) ≡ false
  fixedMismatch = refl

  unboundedMismatch : use {empty} (var here) z (s z) ≡ false
  unboundedMismatch = refl

  -- The first argument also uses f. The theorem holds before we
  -- know whether specializing f drops the two remaining binders.
  remaining = (Π (Π (U abstractIndex))) [ a ]

  takeOne : Consumer.Body abstractThree remaining (app (ref 0) a)
  takeOne = call (given first beforeImport) a

  sameBounds : ∀ b (σ : Map Term F empty) →
               Both (CoversArrow b σ abstractThree remaining →
                     Closed.Covers b (Close.replay σ (outer (joint (s abstractIndex)))))
                    (Closed.Covers b (Close.replay σ (outer (joint (s abstractIndex)))) →
                     CoversArrow b σ abstractThree remaining)
  sameBounds b σ = direct b σ takeOne

  smaller : Forms (sub (supply i) remaining) (single (finite (numeral 4)))
  smaller = specialize (supply i) (specialize (cons a var) (whole abstractIndex))
