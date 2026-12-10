{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module FunctionTarget where

open import FunctionTerms
open import FunctionConversion using (U; One; inside; here; later; contractApp; Both; both)
open import FiniteTranslation using (Bare; encode)
open import WellFounded using (Acc; intro)

-- The reused syntax has a fixed, inert result slot in each target lambda.
data Target : Term → Set where
  name : ∀ i → Target (var i)
  sort : ∀ i → Target (U i)
  rigid : ∀ c → Target (node (constant c) end)
  product : ∀ {A B} → Target A → Target B → Target (Pi A B)
  lambda : ∀ {A t} → Target A → Target t → Target (Bare A t)
  call : ∀ {f a} → Target f → Target a → Target (App f a)

rename : ∀ {t} ρ → Target t → Target (ren ρ t)
rename ρ (name i) = name (ρ i)
rename ρ (sort i) = sort i
rename ρ (rigid c) = rigid c
rename ρ (product a b) = product (rename ρ a) (rename (liftR inner ρ) b)
rename ρ (lambda a t) = lambda (rename ρ a) (rename (liftR inner ρ) t)
rename ρ (call f a) = call (rename ρ f) (rename ρ a)

beneath : ∀ σ → (∀ i → Target (σ i)) → ∀ i → Target (liftS inner σ i)
beneath σ law zero = name zero
beneath σ law (suc i) = rename suc (law i)

substitute : ∀ {t} σ → (∀ i → Target (σ i)) → Target t → Target (sub σ t)
substitute σ law (name i) = law i
substitute σ law (sort i) = sort i
substitute σ law (rigid c) = rigid c
substitute σ law (product a b) =
  product (substitute σ law a) (substitute (liftS inner σ) (beneath σ law) b)
substitute σ law (lambda a t) =
  lambda (substitute σ law a) (substitute (liftS inner σ) (beneath σ law) t)
substitute σ law (call f a) = call (substitute σ law f) (substitute σ law a)

instantiate : ∀ {v t} → Target v → Target t → Target (t [ v ])
instantiate {v} a = substitute (single v) atVar
  where
    atVar : ∀ i → Target (single v i)
    atVar zero = a
    atVar (suc i) = name i

encoded : ∀ t → Target (encode t)
encoded (var i) = name i
encoded (U i) = sort (suc i)
encoded (node (constant c) end) = rigid c
encoded (Pi A B) = product (encoded A) (encoded B)
encoded (Lam A B t) = lambda (encoded A) (call (lambda (encoded B) (name 0)) (encoded t))
encoded (App f a) = call (encoded f) (encoded a)
encoded (Let A v t) =
  call (lambda (encoded A) (rename suc (instantiate (encoded v) (encoded t)))) (encoded v)

-- Target reduction contracts beta anywhere in this grammar.
data Beta : Term → Term → Set where
  beta : ∀ {A t a} → Beta (App (Bare A t) a) (t [ a ])
  piDomain : ∀ {A C B} → Beta A C → Beta (Pi A B) (Pi C B)
  piBody : ∀ {A B D} → Beta B D → Beta (Pi A B) (Pi A D)
  lamDomain : ∀ {A C t} → Beta A C → Beta (Bare A t) (Bare C t)
  lamBody : ∀ {A t u} → Beta t u → Beta (Bare A t) (Bare A u)
  operator : ∀ {f g a} → Beta f g → Beta (App f a) (App g a)
  operand : ∀ {f a b} → Beta a b → Beta (App f a) (App f b)

targetStep : ∀ {t u} → Target t → One t u → Both (Beta t u) (Target u)
targetStep (sort _) (inside ())
targetStep (rigid _) (inside ())
targetStep (call (lambda _ t) a) contractApp = both beta (instantiate a t)
targetStep (product a b) (inside (here p)) with targetStep a p
... | both step a′ = both (piDomain step) (product a′ b)
targetStep (product a b) (inside (later (here p))) with targetStep b p
... | both step b′ = both (piBody step) (product a b′)
targetStep (lambda a t) (inside (here p)) with targetStep a p
... | both step a′ = both (lamDomain step) (lambda a′ t)
targetStep (lambda a t) (inside (later (here (inside ()))))
targetStep (lambda a t) (inside (later (later (here p)))) with targetStep t p
... | both step t′ = both (lamBody step) (lambda a t′)
targetStep (call f a) (inside (here p)) with targetStep f p
... | both step f′ = both (operator step) (call f′ a)
targetStep (call f a) (inside (later (here p))) with targetStep a p
... | both step a′ = both (operand step) (call f a′)

Backwards : (Term → Term → Set) → Term → Term → Set
Backwards R u t = R t u

rawAccessible : ∀ {t} → Target t → Acc (Backwards Beta) t → Acc (Backwards One) t
rawAccessible grammar (intro t children) = intro t descend
  where
    descend : ∀ u → One t u → Acc (Backwards One) u
    descend u reduction with targetStep grammar reduction
    ... | both step result = rawAccessible result (children u step)
