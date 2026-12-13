{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module TargetEmbedding where

open import Agda.Builtin.Bool using (true)
open import FunctionTerms
open import FunctionConversion using (U; Path; stop; _then_; Join; meet)
open import FunctionTarget using (Beta; beta; piDomain; piBody; lamDomain; lamBody; operator; operand)
import RawTerms
module R = RawTerms true
open import RawConversion true using (One; inside; here; later; contractApp; equal; step; parallel)
open import RawExchange true using (Converts; reduces; follows; backwards)

-- Keep the target's inert result slot. This map preserves reduction,
-- with no requirement that the image type-check as an annotated term.
embed : Term → R.Term
embed (var i) = R.var i
embed (U i) = R.node (R.universe i) R.end
embed (node (constant c) end) = R.node (R.constant c) R.end
embed (Pi A B) = R.Pi (embed A) (embed B)
embed (Lam A B t) = R.Lam (embed A) (embed B) (embed t)
embed (App f x) = R.App (embed f) (embed x)
embed (Let A x t) = R.Let (embed A) (embed x) (embed t)

lift : ∀ (ρ θ : Ren) → (∀ i → ρ i ≡ θ i) → ∀ i → liftR inner ρ i ≡ R.liftR R.inner θ i
lift ρ θ eq zero = refl
lift ρ θ eq (suc i) = cong suc (eq i)

rename : ∀ (ρ θ : Ren) → (∀ i → ρ i ≡ θ i) → ∀ t → embed (ren ρ t) ≡ R.ren θ (embed t)
rename ρ θ eq (var i) = cong R.var (eq i)
rename ρ θ eq (U i) = refl
rename ρ θ eq (node (constant _) end) = refl
rename ρ θ eq (Pi A B) rewrite rename ρ θ eq A | rename _ _ (lift ρ θ eq) B = refl
rename ρ θ eq (Lam A B t)
  rewrite rename ρ θ eq A | rename _ _ (lift ρ θ eq) B | rename _ _ (lift ρ θ eq) t = refl
rename ρ θ eq (App f x) rewrite rename ρ θ eq f | rename ρ θ eq x = refl
rename ρ θ eq (Let A x t) rewrite rename ρ θ eq A | rename ρ θ eq x | rename _ _ (lift ρ θ eq) t = refl

shift : ∀ t → embed (ren suc t) ≡ R.ren suc (embed t)
shift = rename suc suc (λ i → refl)

raised : ∀ σ τ → (∀ i → embed (σ i) ≡ τ i) →
         ∀ i → embed (liftS inner σ i) ≡ R.liftS R.inner τ i
raised σ τ law zero = refl
raised σ τ law (suc i) = shift (σ i) ∙ cong (R.ren suc) (law i)

replace : ∀ σ τ → (∀ i → embed (σ i) ≡ τ i) → ∀ t → embed (sub σ t) ≡ R.sub τ (embed t)
replace σ τ law (var i) = law i
replace σ τ law (U i) = refl
replace σ τ law (node (constant _) end) = refl
replace σ τ law (Pi A B)
  rewrite replace σ τ law A | replace _ _ (raised σ τ law) B = refl
replace σ τ law (Lam A B t)
  rewrite replace σ τ law A | replace _ _ (raised σ τ law) B | replace _ _ (raised σ τ law) t = refl
replace σ τ law (App f x) rewrite replace σ τ law f | replace σ τ law x = refl
replace σ τ law (Let A x t)
  rewrite replace σ τ law A | replace σ τ law x | replace _ _ (raised σ τ law) t = refl

instantiate : ∀ t x → embed (t [ x ]) ≡ (embed t R.[ embed x ])
instantiate t x = replace (single x) (R.single (embed x)) (λ { zero → refl ; (suc _) → refl }) t

simulate : ∀ {t u} → Beta t u → One (embed t) (embed u)
simulate (beta {t = t} {a}) rewrite instantiate t a = contractApp
simulate (piDomain p) = inside (here (simulate p))
simulate (piBody p) = inside (later (here (simulate p)))
simulate (lamDomain p) = inside (here (simulate p))
simulate (lamBody p) = inside (later (later (here (simulate p))))
simulate (operator p) = inside (here (simulate p))
simulate (operand p) = inside (later (here (simulate p)))

path : ∀ {t u} → Path Beta t u → Converts (embed t) (embed u)
path stop = reduces equal
path (p then ps) = follows (reduces (step (parallel (simulate p)))) (path ps)

convertible : ∀ {t u} → Join (Path Beta) t u → Converts (embed t) (embed u)
convertible (meet _ p q) = follows (path p) (backwards (path q))
