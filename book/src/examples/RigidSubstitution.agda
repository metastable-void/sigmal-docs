{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RigidSubstitution where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawTerms true
open import RawConversion true

-- Both shifting an outer variable and replacing a field by a projection
-- leave a rigid head. Neither can enable a new contraction.
data Rigid : Term → Set where
  bare : ∀ {i} → Rigid (var i)
  field′ : ∀ {k i} → Rigid (Get on k (var i))

RigidSub : Sub → Set
RigidSub σ = ∀ i → Rigid (σ i)

raised : ∀ {t} → Rigid t → Rigid (ren suc t)
raised bare = bare
raised field′ = field′

lift : ∀ d {σ} → RigidSub σ → RigidSub (liftS d σ)
lift outer h i = h i
lift inner h zero = bare
lift inner h (suc i) = raised (h i)

unchanged : ∀ {t u} → Rigid t → t ⇒ u → t ≡ u
unchanged bare atom = refl
unchanged field′ (keep (atom ▸ done)) = refl

mutual
  pull : ∀ {σ u} t → RigidSub σ → sub σ t ⇒ u →
         Σ Term (λ v → Both (t ⇒ v) (sub σ v ≡ u))
  pull (var i) h p = _ , both atom (unchanged (h i) p)
  pull {σ} (App (var i) a) h p with σ i in eq | h i | p
  ... | _ | bare | keep (atom ▸ q ▸ done) with pull a h q
  ...   | v , both r refl = _ , both (keep (atom ▸ r ▸ done)) (cong (λ z → App z (sub σ v)) eq)
  pull {σ} (App (var i) a) h p | _ | field′ | keep (keep (atom ▸ done) ▸ q ▸ done) with pull a h q
  ...   | v , both r refl = _ , both (keep (atom ▸ r ▸ done)) (cong (λ z → App z (sub σ v)) eq)
  pull {σ} (Get on k (var i)) h p with σ i in eq | h i | p
  ... | _ | bare | keep (atom ▸ done) = _ , both (keep (atom ▸ done)) (cong (Get on k) eq)
  ... | _ | field′ | keep (keep (atom ▸ done) ▸ done) = _ , both (keep (atom ▸ done)) (cong (Get on k) eq)
  pull {σ} (App (Lam A B t) a) h (beta p q)
    with pull t (lift inner h) p | pull a h q
  ... | u , both f refl | v , both g refl = _ , both (beta f g) (subSingle σ u v)
  pull {σ} (Let A v t) h (zeta p q) with pull v h p | pull t (lift inner h) q
  ... | x , both f refl | u , both g refl = _ , both (zeta f g) (subSingle σ u x)
  pull {σ} (Get on k (Rec on ks R xs)) h (projectβ p q) with pullFields xs h q
  ... | ys , both r refl = _ , both (projectβ p r) (pickWalk terms σ p ys refl)
  pull (node f xs) h (keep ps) with pullFields xs h ps
  ... | _ , both qs refl = _ , both (keep qs) refl

  pullFields : ∀ {σ ds} {ys : Fields ds} xs → RigidSub σ → subFields σ xs ⇒ᶠ ys →
               Σ (Fields ds) (λ zs → Both (xs ⇒ᶠ zs) (subFields σ zs ≡ ys))
  pullFields end _ done = _ , both done refl
  pullFields (_▹_ {d} x xs) h (p ▸ ps) with pull x (lift d h) p | pullFields xs h ps
  ... | _ , both q refl | _ , both qs refl = _ , both (q ▸ qs) refl
