{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordReduction where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Unit using (⊤; tt)
open import RawTerms true
open import RawConversion true

-- Rebuild in the supplied order, using each key on the same receiver.
copies : (ks : List Nat) → Term → Fields (slots ks)
copies [] r = end
copies (k ∷ ks) r = Get on k r ▹ copies ks r

rebuild : List Nat → Term → Term → Term
rebuild ks R r = Rec on ks R (copies ks r)

at-key : ∀ {k ks} (p : Select k ks) r → pick p (copies ks r) ≡ Get on k r
at-key (first refl _) r = refl
at-key (skip _ p) r = at-key p r

observed : ∀ {k ks} → Select k ks → ∀ R r → Get on k (rebuild ks R r) ⇒ Get on k r
observed {k} {ks} p R r with projectβ {on} {on} {k} {ks} {R} p (stayFields (copies ks r))
... | step′ rewrite at-key p r = step′

-- Once the receiver is a literal with distinct keys, every copy contracts.
data Distinct : List Nat → Set where
  empty : Distinct []
  extend : ∀ {k ks} → Absent k ks → Distinct ks → Distinct (k ∷ ks)

later-key : ∀ {k js} → Absent k js → ∀ {i} → Select i js → i ≡ k → Empty
later-key (miss different _) (first eq _) refl = different eq
later-key (miss _ tail) (skip _ q) eq = later-key tail q eq

copied : ∀ r js (ys : Fields (slots js)) → Distinct js →
         (∀ {k} (q : Select k js) → Get on k r ⇒ pick q ys) →
         copies js r ⇒ᶠ ys
copied r [] end _ project-at = done
copied r (j ∷ js) (y ▹ ys) (extend a rest) project-at =
  project-at (first refl a) ▸ copied r js ys rest (λ q → project-at (skip (later-key a q) q))

at-literal : ∀ {ks} → Distinct ks → ∀ R xs →
             rebuild ks R (Rec on ks R xs) ⇒ Rec on ks R xs
at-literal {ks} d R xs = keep (stay R ▸ copied _ ks xs d (λ p → projectβ p (stayFields xs)))

no-duplicate : ∀ {k} → Select k (k ∷ k ∷ []) → Empty
no-duplicate (first _ (miss different _)) = different refl
no-duplicate (skip different _) = different refl

-- A free variable and a literal have no common reduct, even for zero fields.
variable-only : ∀ {i t} → Steps (var i) t → t ≡ var i
variable-only stop = refl
variable-only (atom then ps) = variable-only ps

no-variable : ∀ {ks R xs i} → Steps (Rec on ks R xs) (var i) → Empty
no-variable (keep (_ ▸ _) then ps) = no-variable ps

no-eta : ∀ {i ks R xs} → var i ≈ Rec on ks R xs → Empty
no-eta eq with commonReduct eq
... | meet t a b rewrite variable-only a = no-variable b

-- A conversion may go backwards through a discarded argument that contains
-- records. Its common reduct gives two forward paths without that detour.
ordinary : Form → Set
ordinary (rowEnd _) = Empty
ordinary (rowField _ _) = Empty
ordinary (literal _ _) = Empty
ordinary (project _ _) = Empty
ordinary _ = ⊤

mutual
  Plain : Term → Set
  Plain (var _) = ⊤
  Plain (node f xs) = Both (ordinary f) (PlainFields xs)

  PlainFields : ∀ {ds} → Fields ds → Set
  PlainFields end = ⊤
  PlainFields (x ▹ xs) = Both (Plain x) (PlainFields xs)

mutual
  renamed : ∀ ρ t → Plain t → Plain (ren ρ t)
  renamed ρ (var i) p = tt
  renamed ρ (node _ xs) (both f ps) = both f (renamed-fields ρ xs ps)

  renamed-fields : ∀ {ds} ρ (xs : Fields ds) → PlainFields xs → PlainFields (renFields ρ xs)
  renamed-fields ρ end _ = tt
  renamed-fields ρ (_▹_ {d} x xs) (both p ps) =
    both (renamed (liftR d ρ) x p) (renamed-fields ρ xs ps)

PlainSub : Sub → Set
PlainSub σ = ∀ i → Plain (σ i)

under : ∀ d σ → PlainSub σ → PlainSub (liftS d σ)
under outer σ h i = h i
under inner σ h zero = tt
under inner σ h (suc i) = renamed suc (σ i) (h i)

mutual
  substituted : ∀ σ → PlainSub σ → ∀ t → Plain t → Plain (sub σ t)
  substituted σ h (var i) _ = h i
  substituted σ h (node _ xs) (both f ps) = both f (substituted-fields σ h xs ps)

  substituted-fields : ∀ {ds} σ → PlainSub σ → (xs : Fields ds) → PlainFields xs → PlainFields (subFields σ xs)
  substituted-fields σ h end _ = tt
  substituted-fields σ h (_▹_ {d} x xs) (both p ps) =
    both (substituted _ (under d σ h) x p) (substituted-fields σ h xs ps)

replace : ∀ t a → Plain t → Plain a → Plain (t [ a ])
replace t a p q = substituted (single a) (λ { zero → q ; (suc _) → tt }) t p

mutual
  closed : ∀ {t u} → Plain t → One t u → Plain u
  closed (both _ (both (both _ (both _ (both _ (both p _)))) (both q _))) (contractApp {t = t} {a}) =
    replace t a p q
  closed (both _ (both _ (both q (both p _)))) (contractLet {v = v} {t}) = replace t v p q
  closed (both () _) (contractGet _)
  closed (both f ps) (inside r) = both f (closed-fields ps r)

  closed-fields : ∀ {ds} {xs ys : Fields ds} → PlainFields xs → OneField xs ys → PlainFields ys
  closed-fields (both p ps) (here r) = both (closed p r) ps
  closed-fields (both p ps) (later r) = both p (closed-fields ps r)

PlainStep : Term → Term → Set
PlainStep t u = Both (Plain t) (One t u)

restrict : ∀ {t u} → Plain t → Seq t u → Path PlainStep t u
restrict p stop = stop
restrict p (r then rs) = both p r then restrict (closed p r) rs

conservative : ∀ {t u} → Plain t → Plain u → t ≈ u → Join (Path PlainStep) t u
conservative p q eq with ordinaryJoin eq
... | meet v ts us = meet v (restrict p ts) (restrict q us)

include : ∀ {t u} → Path PlainStep t u → t ≈ u
include stop = equal
include (both _ r then rs) = chain (step (parallel r)) (include rs)

sufficient : ∀ {t u} → Join (Path PlainStep) t u → t ≈ u
sufficient (meet _ ts us) = chain (include ts) (back (include us))
