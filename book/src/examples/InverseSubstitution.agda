{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module InverseSubstitution where

open import Agda.Builtin.Bool using (true)
open import RawTerms true
open import RawEquality true using (termEq; yes; no; incomplete)

-- A branch chooses which occurrences came from the substituted variable.
data Choices (A : Set) : Set where
  one : A → Choices A
  either : Choices A → Choices A → Choices A

data Has {A : Set} (x : A) : Choices A → Set where
  here : Has x (one x)
  left : ∀ {a b} → Has x a → Has x (either a b)
  right : ∀ {a b} → Has x b → Has x (either a b)

map : ∀ {A B} → (A → B) → Choices A → Choices B
map f (one a) = one (f a)
map f (either a b) = either (map f a) (map f b)

mapped : ∀ {A B x xs} (f : A → B) → Has x xs → Has (f x) (map f xs)
mapped f here = here
mapped f (left p) = left (mapped f p)
mapped f (right p) = right (mapped f p)

pair : ∀ {d ds} → Choices Term → Choices (Fields ds) → Choices (Fields (d ∷ ds))
pair (one t) xs = map (t ▹_) xs
pair (either a b) xs = either (pair a xs) (pair b xs)

paired : ∀ {d ds t ts a} {bs : Choices (Fields ds)} → Has t a → Has ts bs →
         Has (_▹_ {d} t ts) (pair a bs)
paired here q = mapped (_ ▹_) q
paired (left p) q = left (paired p q)
paired (right p) q = right (paired p q)

-- Opening a slot shifts the other variables. Under a binder, the new
-- variable at zero stays local and the whole substitution shifts by one.
data Image (i : Nat) (ρ : Ren) (v : Term) : Nat → Term → Set where
  slot : Image i ρ v i v
  kept : ∀ j → Image i ρ v (ρ j) (var j)

record Opening : Set where
  constructor openAt
  field
    index : Nat
    skip : Ren
    value : Term
    fill : Sub
    image : ∀ j → Image index skip value j (fill j)
open Opening

start : Term → Opening
start v = openAt 0 suc v (single v) λ { zero → slot ; (suc j) → kept j }

past : ∀ {i ρ v j t} → Image i ρ v j t →
       Image (suc i) (liftR inner ρ) (ren suc v) (suc j) (ren suc t)
past slot = slot
past (kept j) = kept (suc j)

under : Scope → Opening → Opening
under outer o = o
under inner o = openAt (suc (index o)) (liftR inner (skip o)) (ren suc (value o))
  (liftS inner (fill o)) λ { zero → kept 0 ; (suc j) → past (image o j) }

offer : Opening → Term → Choices Term → Choices Term
offer o t xs with termEq t (value o)
... | yes _ = either (one (var (index o))) xs
... | no _ = xs

hit : ∀ o xs → Has (var (index o)) (offer o (value o) xs)
hit o xs with termEq (value o) (value o)
... | yes _ = left here
... | no bad with bad refl
...   | ()

also : ∀ o t {u xs} → Has u xs → Has u (offer o t xs)
also o t p with termEq t (value o)
... | yes _ = right p
... | no _ = p

mutual
  bodies : Opening → Term → Choices Term
  bodies o t = offer o t (keep o t)

  keep : Opening → Term → Choices Term
  keep o (var j) = one (var (skip o j))
  keep o (node f ts) = map (node f) (children o ts)

  children : ∀ {ds} → Opening → Fields ds → Choices (Fields ds)
  children o end = one end
  children o (_▹_ {d} t ts) = pair (bodies (under d o) t) (children o ts)

variableCase : ∀ o {j t} → Image (index o) (skip o) (value o) j t → Has (var j) (bodies o t)
variableCase o slot = hit o _
variableCase o (kept j) = also o (var j) here

mutual
  covers : ∀ o t → Has t (bodies o (sub (fill o) t))
  covers o (var i) = variableCase o (image o i)
  covers o (node f ts) = also o _ (mapped (node f) (coversFields o ts))

  coversFields : ∀ {ds} o (ts : Fields ds) → Has ts (children o (subFields (fill o) ts))
  coversFields o end = here
  coversFields o (_▹_ {outer} t ts) = paired (covers o t) (coversFields o ts)
  coversFields o (_▹_ {inner} t ts) = paired (covers (under inner o) t) (coversFields o ts)
