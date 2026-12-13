{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

open import Agda.Builtin.Bool using (Bool)
module RawDefinitions (records : Bool) where

open import RawTerms records
open import RawConversion records
import RawExchange records as X
open import RawExchange records using
  (Converts; reduces; backwards; follows; swaps; Across; Pairs; node′; nil; _∥_; unchanged;
   unchanged-fields; renamed; products; meet-up-to-order; via; columns; fixedUniverse)

mapConversion : (wrap : Term → Term) →
  (∀ {t u} → t ⇒ u → wrap t ⇒ wrap u) → ∀ {t u} → t ≈ u → wrap t ≈ wrap u
mapConversion wrap lift equal = equal
mapConversion wrap lift (step p) = step (lift p)
mapConversion wrap lift (back p) = back (mapConversion wrap lift p)
mapConversion wrap lift (chain p q) = chain (mapConversion wrap lift p) (mapConversion wrap lift q)

renConv : (ρ : Ren) → ∀ {t u} → t ≈ u → ren ρ t ≈ ren ρ u
renConv ρ = mapConversion (ren ρ) (renStep ρ)

subConv : (σ : Sub) → ∀ {t u} → t ≈ u → sub σ t ≈ sub σ u
subConv σ = mapConversion (sub σ) (subStep σ σ (λ i → stay (σ i)))

equality : ∀ {t u} → t ≡ u → t ≈ u
equality refl = equal

-- Substitution and each enclosing term form respect reduction and entry exchange.
mapBoth : (wrap : Term → Term) → (∀ {t u} → t ⇒ u → wrap t ⇒ wrap u) →
          (∀ {t u} → Across t u → Across (wrap t) (wrap u)) →
          ∀ {t u} → Converts t u → Converts (wrap t) (wrap u)
mapBoth f r s (reduces p) = reduces (mapConversion f r p)
mapBoth f r s (swaps p) = swaps (s p)
mapBoth f r s (backwards p) = backwards (mapBoth f r s p)
mapBoth f r s (follows p q) = follows (mapBoth f r s p) (mapBoth f r s q)

renameAll : (ρ : Ren) → ∀ {t u} → Converts t u → Converts (ren ρ t) (ren ρ u)
renameAll ρ = mapBoth (ren ρ) (renStep ρ) (renamed ρ)

substAll : (σ : Sub) → ∀ {t u} → Converts t u → Converts (sub σ t) (sub σ u)
substAll σ = mapBoth (sub σ) (subStep σ σ (λ i → stay (σ i)))
  (X.Map.term terms X.Related (λ h i → h i) X.under {x = σ} {σ} (λ i → unchanged (σ i)))

liftConv : (d : Scope) (σ τ : Sub) → (∀ i → Converts (σ i) (τ i)) →
           ∀ i → Converts (liftS d σ i) (liftS d τ i)
liftConv outer σ τ law = law
liftConv inner σ τ law zero = reduces equal
liftConv inner σ τ law (suc i) = renameAll suc (law i)

mutual
  atVariables : (σ τ : Sub) → (∀ i → Converts (σ i) (τ i)) → (t : Term) → Converts (sub σ t) (sub τ t)
  atVariables σ τ law (var i) = law i
  atVariables σ τ law (node f ts) = atFields σ τ law ts (node f) keep node′

  atFields : (σ τ : Sub) → (∀ i → Converts (σ i) (τ i)) → ∀ {ds} (ts : Fields ds) →
    (wrap : Fields ds → Term) → (∀ {us vs} → us ⇒ᶠ vs → wrap us ⇒ wrap vs) →
    (∀ {us vs} → Pairs us vs → Across (wrap us) (wrap vs)) →
    Converts (wrap (subFields σ ts)) (wrap (subFields τ ts))
  atFields σ τ law end wrap lift pair = reduces equal
  atFields σ τ law (_▹_ {d} t ts) wrap lift pair =
    follows (mapBoth (λ x → wrap (x ▹ subFields σ ts)) (λ p → lift (p ▸ stayFields _))
                       (λ p → pair (p ∥ unchanged-fields _))
                       (atVariables (liftS d σ) (liftS d τ) (liftConv d σ τ law) t))
            (atFields σ τ law ts (λ xs → wrap (sub (liftS d τ) t ▹ xs))
                      (λ ps → lift (stay _ ▸ ps)) (λ ps → pair (unchanged _ ∥ ps)))

-- A definition refers to the preceding entries. Types are irrelevant to raw expansion.
data Env : Set where
  empty  : Env
  assume : Env → Env
  define : Env → Term → Env

-- Keep the original binder positions, so expanded subterms still live in the same context.
expand : Env → Sub
expand empty i = var i
expand (assume Γ) i = liftS inner (expand Γ) i
expand (define Γ v) zero = ren suc (sub (expand Γ) v)
expand (define Γ v) (suc i) = ren suc (expand Γ i)

data Body : Env → Nat → Term → Set where
  newest : ∀ {Γ v} → Body (define Γ v) zero (ren suc v)
  pastVar : ∀ {Γ i v} → Body Γ i v → Body (assume Γ) (suc i) (ren suc v)
  pastDef : ∀ {Γ i v w} → Body Γ i v → Body (define Γ w) (suc i) (ren suc v)

-- Adding a binder shifts every occurrence from the previous context.
expandShift : (σ τ : Sub) → (∀ i → τ (suc i) ≡ ren suc (σ i)) → ∀ t →
              sub τ (ren suc t) ≡ ren suc (sub σ t)
expandShift σ τ law t = subRen τ suc (λ i → ren suc (σ i)) law t ∙
  sym (renSub suc σ (λ i → ren suc (σ i)) (λ i → refl) t)

unfolds : ∀ {Γ i v} → Body Γ i v → expand Γ i ≡ sub (expand Γ) v
unfolds (newest {Γ} {v}) =
  sym (expandShift (expand Γ) (expand (define Γ v)) (λ i → refl) v)
unfolds (pastVar {Γ} {i} {v} p) = cong (ren suc) (unfolds p) ∙
  sym (expandShift (expand Γ) (expand (assume Γ)) (λ j → refl) v)
unfolds (pastDef {Γ} {i} {v} {w} p) = cong (ren suc) (unfolds p) ∙
  sym (expandShift (expand Γ) (expand (define Γ w)) (λ j → refl) v)

-- Add one-step lookup of actual definitions to raw conversion with exchange.
-- The instances rule closes them under capture-avoiding substitution into any term.
data In (Γ : Env) : Term → Term → Set where
  direct : ∀ {t u} → Converts t u → In Γ t u
  unfold : ∀ {i v} → Body Γ i v → In Γ (var i) v
  reverse : ∀ {t u} → In Γ t u → In Γ u t
  trans : ∀ {t u v} → In Γ t u → In Γ u v → In Γ t v
  instances : (σ τ : Sub) (t : Term) → (∀ i → In Γ (σ i) (τ i)) →
              In Γ (sub σ t) (sub τ t)

raw : ∀ {Γ t u} → t ≈ u → In Γ t u
raw p = direct (reduces p)

fullExpansion : ∀ {Γ t u} → In Γ t u → Converts (sub (expand Γ) t) (sub (expand Γ) u)
fullExpansion {Γ} (direct p) = substAll (expand Γ) p
fullExpansion (unfold p) = reduces (equality (unfolds p))
fullExpansion (reverse p) = backwards (fullExpansion p)
fullExpansion (trans p q) = follows (fullExpansion p) (fullExpansion q)
fullExpansion {Γ} (instances σ τ t law) = follows (reduces (equality (fuse σ)))
  (follows (atVariables (composed σ) (composed τ) (λ i → fullExpansion (law i)) t)
           (backwards (reduces (equality (fuse τ)))))
  where
    composed : Sub → Sub
    composed θ i = sub (expand Γ) (θ i)
    fuse : (θ : Sub) → sub (expand Γ) (sub θ t) ≡ sub (composed θ) t
    fuse θ = subSub (expand Γ) θ (composed θ) (λ i → refl) t

-- A substitution between contexts must respect each definition it crosses.
Respects : Env → Env → Sub → Set
Respects Γ Δ σ = ∀ {i v} → Body Γ i v → In Δ (σ i) (sub σ v)

substIn : ∀ {Γ Δ t u} (ρ : Sub) → Respects Γ Δ ρ →
          In Γ t u → In Δ (sub ρ t) (sub ρ u)
substIn ρ lookup (direct p) = direct (substAll ρ p)
substIn ρ lookup (unfold p) = lookup p
substIn ρ lookup (reverse p) = reverse (substIn ρ lookup p)
substIn ρ lookup (trans p q) = trans (substIn ρ lookup p) (substIn ρ lookup q)
substIn ρ lookup (instances σ τ t law) = trans (raw (equality (fuse σ)))
  (trans (instances (composed σ) (composed τ) t (λ i → substIn ρ lookup (law i)))
         (raw (back (equality (fuse τ)))))
  where
    composed : Sub → Sub
    composed θ i = sub ρ (θ i)
    fuse : (θ : Sub) → sub ρ (sub θ t) ≡ sub (composed θ) t
    fuse θ = subSub ρ θ (composed θ) (λ i → refl) t

asRenaming : ∀ ρ t → sub (λ i → var (ρ i)) t ≡ ren ρ t
asRenaming ρ t = sym (subRen var ρ (λ i → var (ρ i)) (λ i → refl) t) ∙
                 subId var (λ i → refl) (ren ρ t)

renameIn : ∀ {Γ Δ t u} (ρ : Ren) →
  (∀ {i v} → Body Γ i v → In Δ (var (ρ i)) (ren ρ v)) →
  In Γ t u → In Δ (ren ρ t) (ren ρ u)
renameIn {t = t} {u} ρ lookup p = trans (raw (back (equality (asRenaming ρ t))))
  (trans (substIn (λ i → var (ρ i))
           (λ {i} {v} q → trans (lookup q) (raw (back (equality (asRenaming ρ v))))) p)
         (raw (equality (asRenaming ρ u))))

fromVariables : ∀ {Γ} (σ : Sub) → (∀ i → In Γ (var i) (σ i)) →
                ∀ t → In Γ t (sub σ t)
fromVariables σ law t = trans (raw (back (equality (subId var (λ i → refl) t))))
                              (instances var σ t law)

variableExpansion : ∀ Γ i → In Γ (var i) (expand Γ i)
variableExpansion empty i = raw equal
variableExpansion (assume Γ) zero = raw equal
variableExpansion (assume Γ) (suc i) =
  renameIn suc (λ p → unfold (pastVar p)) (variableExpansion Γ i)
variableExpansion (define Γ v) zero = trans (unfold newest)
  (renameIn suc (λ p → unfold (pastDef p))
            (fromVariables (expand Γ) (variableExpansion Γ) v))
variableExpansion (define Γ v) (suc i) =
  renameIn suc (λ p → unfold (pastDef p)) (variableExpansion Γ i)

termExpansion : ∀ Γ t → In Γ t (sub (expand Γ) t)
termExpansion Γ = fromVariables (expand Γ) (variableExpansion Γ)

fromFull : ∀ {Γ t u} → Converts (sub (expand Γ) t) (sub (expand Γ) u) → In Γ t u
fromFull {Γ} {t} {u} p = trans (termExpansion Γ t)
                               (trans (direct p) (reverse (termExpansion Γ u)))

localPiInjective : ∀ {Γ A B C D} → In Γ (Pi A B) (Pi C D) →
                   Both (In Γ A C) (In (assume Γ) B D)
localPiInjective {Γ} p with products (fullExpansion p)
... | both domains codomains = both (fromFull domains) (fromFull {Γ = assume Γ} codomains)

-- A let body can use the equality for the binder it introduces.
dropRaised : ∀ a t → sub (single a) (ren suc t) ≡ t
dropRaised a t = subRen (single a) suc var (λ i → refl) t ∙ subId var (λ i → refl) t

localPi : ∀ {Γ A B C D} → In Γ A C → In (assume Γ) B D → In Γ (Pi A B) (Pi C D)
localPi {Γ} {A} {B} {C} p q = fromFull
  (follows (mapBoth (λ x → Pi x (sub (expand (assume Γ)) B))
      (λ r → keep (r ▸ stay _ ▸ done))
      (λ r → node′ (r ∥ unchanged _ ∥ nil)) (fullExpansion p))
         (mapBoth (Pi (sub (expand Γ) C))
      (λ r → keep (stay _ ▸ r ▸ done))
      (λ r → node′ (unchanged _ ∥ r ∥ nil)) (fullExpansion q)))

-- In A : U 0, T = A → A, Alias = T, the domain still refers to the outer A.
aliases : Env
aliases = define (define (assume empty) (Pi (var zero) (var (suc zero)))) (var zero)

aliasResult : In aliases (var 0) (Pi (var 2) (var 3))
aliasResult = termExpansion aliases (var 0)

rigidVariable : In (assume empty) (var zero) (U zero) → Empty
rigidVariable p with meet-up-to-order (backwards (fullExpansion p))
... | via a h b rewrite universeSteps a | fixedUniverse h =
  universeIsNotNeutral (variableHead zero) (back (fromSteps b))

-- Crossing a fresh assumption is free. Crossing a definition substitutes into its initializer.
underAssumption : ∀ {Γ Δ} (σ : Sub) → Respects Γ Δ σ →
                  Respects (assume Γ) (assume Δ) (liftS inner σ)
underAssumption σ law (pastVar {v = v} p) = trans
  (renameIn suc (λ q → unfold (pastVar q)) (law p))
  (raw (back (equality (expandShift σ (liftS inner σ) (λ i → refl) v))))

underDefinition : ∀ {Γ Δ} (σ : Sub) (v : Term) → Respects Γ Δ σ →
  Respects (define Γ v) (define Δ (sub σ v)) (liftS inner σ)
underDefinition σ v law newest = trans (unfold newest)
  (raw (back (equality (expandShift σ (liftS inner σ) (λ i → refl) v))))
underDefinition σ w law (pastDef {v = v} p) = trans
  (renameIn suc (λ q → unfold (pastDef q)) (law p))
  (raw (back (equality (expandShift σ (liftS inner σ) (λ i → refl) v))))

supply : ∀ {Γ} a → Respects (assume Γ) Γ (single a)
supply a (pastVar {v = v} p) = trans (unfold p) (raw (back (equality (dropRaised a v))))

discharge : ∀ {Γ} v → Respects (define Γ v) Γ (single v)
discharge v newest = raw (back (equality (dropRaised v v)))
discharge a (pastDef {v = v} p) = trans (unfold p) (raw (back (equality (dropRaised a v))))

-- The actual body supplies both directions, even when a fresh variable would get stuck.
expandDischarged : ∀ Γ v t → ren suc (sub (expand Γ) (t [ v ])) ≡ sub (expand (define Γ v)) t
expandDischarged Γ v t = cong (ren suc) (subSub (expand Γ) (single v) rhs (λ i → refl) t) ∙
                         renSub suc rhs (expand (define Γ v)) atIndex t
  where
    rhs : Sub
    rhs i = sub (expand Γ) (single v i)
    atIndex : ∀ i → ren suc (rhs i) ≡ expand (define Γ v) i
    atIndex zero = refl
    atIndex (suc i) = refl

restoreDefinition : ∀ {Γ v t u} → In Γ (t [ v ]) (u [ v ]) → In (define Γ v) t u
restoreDefinition {Γ} {v} {t} {u} p = fromFull
  (follows (reduces (back (equality (expandDischarged Γ v t))))
           (follows (renameAll suc (fullExpansion p)) (reduces (equality (expandDischarged Γ v u)))))

letBody : ∀ {Γ A v t u} → In (define Γ v) t u → In Γ (Let A v t) (Let A v u)
letBody {v = v} p = trans (raw (step (zeta (stay v) (stay _))))
  (trans (substIn (single v) (discharge v) p) (raw (back (step (zeta (stay v) (stay _))))))

localLam : ∀ {Γ A B t C D u} → In Γ A C → In (assume Γ) B D → In (assume Γ) t u →
           In Γ (Lam A B t) (Lam C D u)
localLam {Γ} {A} {B} {t} {C} {D} p q r = fromFull
  (follows (mapBoth (λ x → Lam x (insideTerm B) (insideTerm t))
      (λ z → keep (z ▸ stay _ ▸ stay _ ▸ done))
      (λ z → node′ (z ∥ unchanged _ ∥ unchanged _ ∥ nil)) (fullExpansion p))
   (follows (mapBoth (λ x → Lam (sub (expand Γ) C) x (insideTerm t))
      (λ z → keep (stay _ ▸ z ▸ stay _ ▸ done))
      (λ z → node′ (unchanged _ ∥ z ∥ unchanged _ ∥ nil)) (fullExpansion q))
          (mapBoth (Lam (sub (expand Γ) C) (insideTerm D))
      (λ z → keep (stay _ ▸ stay _ ▸ z ▸ done))
      (λ z → node′ (unchanged _ ∥ unchanged _ ∥ z ∥ nil)) (fullExpansion r))))
  where
    insideTerm = sub (expand (assume Γ))

-- A declaration can reduce inside the field type or under its binder.
data FromCons (e : Enabled records) (k : Nat) (A B : Term) : Term → Set where
  parts : ∀ {C D} → Steps A C → Steps B D → FromCons e k A B (RCons e k C D)

consSteps : ∀ {e k A B t} → Steps (RCons e k A B) t → FromCons e k A B t
consSteps stop = parts stop stop
consSteps (keep (p ▸ q ▸ done) then ps) with consSteps ps
... | parts a b = parts (p then a) (q then b)

splitRow : ∀ {Γ e h k j A B C D} → In Γ (RCons e k A B) (RCons h j C D) →
        Both (k ≡ j) (Both (In Γ A C) (In (assume Γ) B D))
splitRow {Γ} p with meet-up-to-order (fullExpansion p)
... | via a h b with consSteps a | consSteps b
...   | parts l m | parts r n with columns h
...     | both k (both x y) = both k
  (both (fromFull (X.sufficient (via l x r))) (fromFull {Γ = assume Γ} (X.sufficient (via m y n))))
