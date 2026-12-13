{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module InitializerBudget where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawTerms true
open import RawConversion true using (U; One; inside; here; later)
open import RecordConversion using (run; next; halt; advance; prepend; Result)
open import RecordBudget using (Ready)
open import NestedTyping
open import NestedReduction using (validType)
open import NestedBudget using (Halts)

-- The strategy visits the annotation and initializer before contracting a let.
-- No assumption about the normal form of the body is needed.
afterStep : ∀ {t u} (p : One t u) {r : Result u} → Ready (prepend p r) → Ready r
afterStep p h refl = h refl

beforeStep : ∀ {t u} (p : One t u) {r : Result u} → Ready r → Ready (prepend p r)
beforeStep p {RecordConversion.exhausted} h _ = h refl
beforeStep p {RecordConversion.answer _ _ _} h ()

initializer : ∀ b T t → Ready (run b (Let T t (U 0))) → Σ Nat (λ k → Ready (run k t))
initializer b T t done with next T
initializer zero T t done | advance p with done refl
... | ()
initializer (suc b) T t done | advance {V} p =
  initializer b V t (afterStep (inside (here p)) done)
initializer b T t done | halt _ with next t
... | halt n = 0 , (λ ())
initializer zero T t done | halt _ | advance p with done refl
... | ()
initializer (suc b) T t done | halt _ | advance {u} p
  with initializer b T u (afterStep (inside (later (here p))) done)
... | k , ready = suc k , beforeStep p ready

-- The unused binding can have any finite level. Its body fixes
-- the level of the whole type at one.
AtOne : Set
AtOne = ∀ {Γ T} → Valid Γ → Γ ⊢ T ∶ U 1 → Σ Nat (λ k → Ready (run k T))

restrict : Halts → AtOne
restrict h g t = h g (atLevel 1 t)

termBudget : AtOne → ∀ {Γ t T} → Valid Γ → Γ ⊢ t ∶ T → Σ Nat (λ k → Ready (run k t))
termBudget h {t = t} {T} g p with validType g p
... | atLevel _ a with h g (let′ a p (universe′ 0))
...   | b , ready = initializer b T t ready

allLevels : AtOne → Halts
allLevels h g (atLevel _ a) = termBudget h g a
