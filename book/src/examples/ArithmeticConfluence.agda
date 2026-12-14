{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ArithmeticConfluence where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (_,_)
open import RawTerms true
open import RawConversion true as C using (_⇒_; Both; both; Join; meet; Path; stop; _then_; append)
import RawExchange true as X
open import ArithmeticContexts using (raise; module Closure)
open import ArithmeticParallel using (module Steps)
open import ArithmeticOverlap using (module With)

module Combined (Rule : Term → Term → Set)
  (roots : ∀ k {t u} → Rule t u → Steps.Step Rule k (raise k t) (raise k u)) where
  open Steps Rule
  open With Rule
  open Closure Rule

  -- Exchange is symmetric. Two exchanges can meet at the original term.
  data Red (k : Nat) (t u : Term) : Set where
    compute : t ⇒ u → Red k t u
    reorder : X.Across t u → Red k t u
    arithmetic : Step k t u → Red k t u

  square : ∀ {k t u v} → Red k t u → Red k t v → Join (Red k) u v
  square (compute p) (compute q) with C.diamond p q
  ... | meet _ a b = meet _ (compute a) (compute b)
  square (reorder p) (reorder q) = meet _ (reorder (X.reverse p)) (reorder (X.reverse q))
  square (arithmetic p) (arithmetic q) with diamond p q
  ... | meet _ a b = meet _ (arithmetic a) (arithmetic b)
  square (reorder p) (compute q) with X.slide p q
  ... | _ , both a b = meet _ (compute a) (reorder b)
  square (compute p) (reorder q) with X.slide q p
  ... | _ , both b a = meet _ (reorder a) (compute b)
  square (arithmetic p) (compute q) with raw p q
  ... | _ , both a b = meet _ (compute a) (arithmetic b)
  square (compute p) (arithmetic q) with raw q p
  ... | _ , both b a = meet _ (arithmetic a) (compute b)
  square (arithmetic p) (reorder q) with order p q
  ... | _ , both a b = meet _ (reorder a) (arithmetic b)
  square (reorder p) (arithmetic q) with order q p
  ... | _ , both b a = meet _ (arithmetic a) (reorder b)

  Many : Nat → Term → Term → Set
  Many k = Path (Red k)

  Meet : Nat → Term → Term → Set
  Meet k = Join (Many k)

  strip : ∀ {k t u v} → Red k t u → Many k t v → Meet k u v
  strip p stop = meet _ stop (p then stop)
  strip p (q then qs) with square p q
  ... | meet _ a b with strip b qs
  ...   | meet _ c d = meet _ (a then c) d

  confluent : ∀ {k t u v} → Many k t u → Many k t v → Meet k u v
  confluent stop qs = meet _ qs stop
  confluent (p then ps) qs with strip p qs
  ... | meet _ a b with confluent ps a
  ...   | meet _ c d = meet _ c (append b d)

  combine : ∀ {k t u v} → Meet k t u → Meet k u v → Meet k t v
  combine (meet _ a b) (meet _ c d) with confluent b c
  ... | meet _ p q = meet _ (append a p) (append d q)

  flip : ∀ {k t u} → Meet k t u → Meet k u t
  flip (meet _ a b) = meet _ b a

  one : ∀ {k t u} → Red k t u → Meet k t u
  one p = meet _ (p then stop) stop

  ordinary : ∀ {k t u} → t C.≈ u → Meet k t u
  ordinary C.equal = meet _ stop stop
  ordinary (C.step p) = one (compute p)
  ordinary (C.back p) = flip (ordinary p)
  ordinary (C.chain p q) = combine (ordinary p) (ordinary q)

  base : ∀ {k t u} → X.Converts t u → Meet k t u
  base (X.reduces p) = ordinary p
  base (X.swaps p) = one (reorder p)
  base (X.backwards p) = flip (base p)
  base (X.follows p q) = combine (base p) (base q)

  join : ∀ {k t u} → Via k t u → Meet k t u
  join (plain p) = base p
  join {k} (plug t p) = one (arithmetic (singleStep (stay t) (roots k p)))
  join (back p) = flip (join p)
  join (chain p q) = combine (join p) (join q)

  -- Read a path out of a product without changing its outer constructor.
  data Parts (k : Nat) (A B : Term) : Term → Set where
    parts : ∀ {P Q} → Via k A P → Via (suc k) B Q → Parts k A B (Pi P Q)

  extend : ∀ {k A B P Q t} → Via k A P → Via (suc k) B Q → Parts k P Q t → Parts k A B t
  extend a b (parts x y) = parts (chain a x) (chain b y)

  split : ∀ {k A B t} → Many k (Pi A B) t → Parts k A B t
  split stop = parts same same
  split (compute (C.keep (p C.▸ q C.▸ C.done)) then ps) = extend (reduce p) (reduce q) (split ps)
  split (reorder (X.node′ (p X.∥ q X.∥ X.nil)) then ps) = extend (permute p) (permute q) (split ps)
  split (arithmetic (keep (p ▸ q ▸ done)) then ps) = extend (sound p) (sound q) (split ps)

  products : ∀ {k A B P Q} → Via k (Pi A B) (Pi P Q) → Both (Via k A P) (Via (suc k) B Q)
  products p with join p
  ... | meet _ l r with split l | split r
  ...   | parts a b | parts c d = both (chain a (back c)) (chain b (back d))

  universeSteps : ∀ {k i t} → Many k (C.U i) t → t ≡ C.U i
  universeSteps stop = refl
  universeSteps (compute (C.keep C.done) then ps) = universeSteps ps
  universeSteps (reorder (X.node′ X.nil) then ps) = universeSteps ps
  universeSteps (arithmetic (keep done) then ps) = universeSteps ps

  levels : ∀ {k i j} → Via k (C.U i) (C.U j) → i ≡ j
  levels q with join q
  ... | meet _ l r with sym (universeSteps l) ∙ universeSteps r
  ...   | refl = refl

  productNotUniverse : ∀ {k A B i} → Via k (Pi A B) (C.U i) → C.Empty
  productNotUniverse q with join q
  ... | meet _ l r with split l | universeSteps r
  ...   | parts _ _ | ()
