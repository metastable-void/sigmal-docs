{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ProjectionIdentity where

open import Agda.Builtin.Bool using (true)
open import RawTerms true
open import RawConversion true using (U; Empty; Both; both; Steps; stop; _then_; keep; atom; _▸_; done; projectβ)
open import RawExchange true using (Permutes; leaf; node′; _∥_; nil)
open import RawDefinitions true using (expand)
open import DeclarationCode using (plain; apply; read; index; _∷′_; empty)
open import NestedConversion using (Meets; join)
open import NestedApplications using (In; specialize)

-- Local definitions have already been expanded. The receiver can
-- reduce internally, provided it can never expose a literal.
Blocked : Term → Set
Blocked r = ∀ {ks T xs} → Steps r (Rec on ks T xs) → Empty

opaqueVar : ∀ {i} → Blocked (var i)
opaqueVar (atom then ps) = opaqueVar ps

data Called (i : Nat) (x : Term) : Term → Set where
  applied : ∀ {y} → Steps x y → Called i x (App (var i) y)

argumentSteps : ∀ {i x u} → Steps (App (var i) x) u → Called i x u
argumentSteps stop = applied stop
argumentSteps (keep (atom ▸ p ▸ done) then ps) with argumentSteps ps
... | applied qs = applied (p then qs)

arguments : ∀ {i j x y} → Permutes (App (var i) x) (App (var j) y) → Permutes x y
arguments stop = stop
arguments (node′ (leaf ∥ p ∥ nil) then ps) = p then arguments ps

-- Recovering a receiver f x is separate from recovering the argument x.
argument : ∀ {i x y} → Meets (App (var i) x) (App (var i) y) → Meets x y
argument (join ps a e b qs) with argumentSteps ps | argumentSteps qs
... | applied p | applied q with a | b
...   | plain apply (index ∷′ c ∷′ empty) | plain apply (index ∷′ d ∷′ empty) =
  join p c (arguments e) d q

call : ∀ {i x} → Blocked (App (var i) x)
call ps with argumentSteps ps
... | ()

data Projected (k : Nat) (r : Term) : Term → Set where
  still : ∀ {s} → Steps r s → Projected k r (Get on k s)

follow : ∀ {k r u} → Blocked r → Steps (Get on k r) u → Projected k r u
follow h stop = still stop
follow h (keep (p ▸ done) then ps) with follow (λ qs → h (p then qs)) ps
... | still qs = still (p then qs)
follow h (projectβ {h = on} _ _ then _) with h stop
... | ()

-- Exchanging entries can only act inside the receiver.
parts : ∀ {k j r s} → Permutes (Get on k r) (Get on j s) → Both (k ≡ j) (Permutes r s)
parts stop = both refl stop
parts (node′ (p ∥ nil) then ps) with parts ps
... | both eq qs = both eq (p then qs)

recover : ∀ {k j r s} → Blocked r → Blocked s → Meets (Get on k r) (Get on j s) →
          Both (k ≡ j) (Meets r s)
recover l r (join ps a e b qs) with follow l ps | follow r qs
... | still p | still q with a | b
...   | plain read (c ∷′ empty) | plain read (d ∷′ empty) with parts e
...     | both eq v = both eq (join p c v d q)

receivers : ∀ {E k j r s} → Blocked (sub (expand E) r) → Blocked (sub (expand E) s) →
            In E (Get on k r) (Get on j s) → Both (k ≡ j) (In E r s)
receivers l r p = recover l r p

-- The forward direction needs no restriction on the receivers.
congruent : ∀ k {r s} → Meets r s → Meets (Get on k r) (Get on k s)
congruent k = specialize {B = Get on k (var 0)} {D = Get on k (var 0)}
  (join stop (plain read (index ∷′ empty)) stop (plain read (index ∷′ empty)) stop)

module Test where
  open import RawTyping true using (param; local) renaming (nil to closed)
  open import NestedReplay using (replay)
  open import RecordReplay using (accepted; rejected; pending)

  R = RCons on 0 (U 0) (RCons on 1 (var 0) (RNil on))
  Γ = param (param (param closed R) R) (Pi R R)
  d = var 2
  e = var 1
  f = var 0
  carrier = Get on 0
  item = Get on 1
  result = item (App f d)

  actual : replay 0 Γ (carrier (App f d)) result ≡ accepted
  actual = refl
  original : replay 0 Γ (carrier d) result ≡ rejected
  original = refl
  other : replay 0 Γ (carrier (App f e)) result ≡ rejected
  other = refl

  idCall = App (Lam R R (var 0)) d
  wait : replay 0 Γ (carrier d) (item idCall) ≡ pending
  wait = refl
  identity : replay 1 Γ (carrier d) (item idCall) ≡ accepted
  identity = refl
  reducedArgument : replay 1 Γ (carrier (App f idCall)) result ≡ accepted
  reducedArgument = refl

  -- Agreement on every projection still allows distinct receivers.
  open import RecordReduction using (rebuild)
  open import NestedExamples using (test)
  open import CompareDeclarations using (same; different)
  copy = rebuild (1 ∷ 0 ∷ []) R d

  distinct : test 0 Γ d copy ≡ different
  distinct = refl
  sameType : test 1 Γ (carrier d) (carrier copy) ≡ same
  sameType = refl
  sameItem : test 1 Γ (item d) (item copy) ≡ same
  sameItem = refl

  -- A call to a function that always returns the same literal loses
  -- the distinction between d and e. The local name must unfold first.
  constantCopy = Lam R R (ren suc copy)
  Δ = local Γ (Pi R R) constantCopy
  atD = App (var 0) (ren suc d)
  atE = App (var 0) (ren suc e)
  hidden : replay 2 Δ (carrier (ren suc d)) (item atE) ≡ accepted
  hidden = refl
  ignored : test 2 Δ (carrier atD) (carrier atE) ≡ same
  ignored = refl

  distinctKeys = RCons on 0 (U 0) (RCons on 1 (U 0) (RNil on))
  differentKeys : test 0 (param closed distinctKeys) (carrier (var 0)) (item (var 0)) ≡ different
  differentKeys = refl