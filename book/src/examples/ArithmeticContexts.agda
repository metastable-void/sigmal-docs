{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ArithmeticContexts where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Nat using (_+_)
open import RawTerms true
open import RawConversion true using (_⇒_; _⇒ᶠ_; _▸_; done; keep; stay; stayFields)
import RawExchange true as X
import RawDefinitions true as D

-- k counts the binders between a term and the fixed declarations.
raise : Nat → Term → Term
raise k = ren (k +_)

below : Scope → Nat → Nat
below outer k = k
below inner k = suc k

Fixed : Nat → Nat → Sub → Set
Fixed k j σ = ∀ i → σ (k + i) ≡ var (j + i)

under : ∀ d {k j σ} → Fixed k j σ → Fixed (below d k) (below d j) (liftS d σ)
under outer p = p
under inner p i = cong (ren suc) (p i)

fixedTerm : ∀ {k j σ} → Fixed k j σ → ∀ t → sub σ (raise k t) ≡ raise j t
fixedTerm {k} {j} {σ} p t = subRen σ (k +_) (λ i → var (j + i)) p t ∙ D.asRenaming (j +_) t

private
  -- A template has its hole at index 0. When the whole template moves
  -- under a binder, the binder takes index 0 and the hole moves to 1.
  exchange : Scope → Ren
  exchange outer i = i
  exchange inner zero = 1
  exchange inner (suc zero) = 0
  exchange inner (suc (suc i)) = suc (suc i)

  put : ∀ d k x t → sub (liftS d (single (raise k x))) (ren (exchange d) t)
                    ≡ (t [ raise (below d k) x ])
  put d k x t = subRen (liftS d (single (raise k x))) (exchange d)
    (single (raise (below d k) x)) (each d) t
    where
      each : ∀ b i → liftS b (single (raise k x)) (exchange b i) ≡ single (raise (below b k) x) i
      each outer i = refl
      each inner zero = renRen suc (k +_) (suc k +_) (λ _ → refl) x
      each inner (suc zero) = refl
      each inner (suc (suc i)) = refl

  drop : ∀ d a t → sub (liftS d (single a)) (ren (liftR d suc) t) ≡ t
  drop d a t = subRen (liftS d (single a)) (liftR d suc) var (each d) t ∙ subId var (λ _ → refl) t
    where
      each : ∀ b i → liftS b (single a) (liftR b suc i) ≡ var i
      each outer i = refl
      each inner zero = refl
      each inner (suc i) = refl

  dropFields : ∀ {ds} a (ts : Fields ds) → subFields (single a) (renFields suc ts) ≡ ts
  dropFields a end = refl
  dropFields a (_▹_ {d} t ts) = cong₂ _▹_ (drop d a t) (dropFields a ts)

module Closure (Rule : Term → Term → Set) where
  -- Each extra equation is used through a single term with a hole.
  -- The hole can be duplicated, ignored or buried under more binders.
  data Via (k : Nat) : Term → Term → Set where
    plain : ∀ {t u} → X.Converts t u → Via k t u
    plug : ∀ {x y} t → Rule x y → Via k (t [ raise k x ]) (t [ raise k y ])
    back : ∀ {t u} → Via k t u → Via k u t
    chain : ∀ {t u v} → Via k t u → Via k u v → Via k t v

  exact : ∀ {k t u} → t ≡ u → Via k t u
  exact p = plain (X.reduces (D.equality p))

  retarget : ∀ {k t u v w} → t ≡ v → u ≡ w → Via k t u → Via k v w
  retarget refl refl p = p

  move : ∀ {k j σ t u} → Fixed k j σ → Via k t u → Via j (sub σ t) (sub σ u)
  move {σ = σ} p (plain e) = plain (D.substAll σ e)
  move {k} {j} {σ} p (plug {x} {y} t e) = retarget (restore x) (restore y) (plug (sub (liftS inner σ) t) e)
    where
      restore : ∀ a → (sub (liftS inner σ) t [ raise j a ]) ≡ sub σ (t [ raise k a ])
      restore a = cong (λ v → sub (liftS inner σ) t [ v ]) (sym (fixedTerm p a)) ∙ sym (subSingle σ t (raise k a))
  move p (back e) = back (move p e)
  move p (chain e f) = chain (move p e) (move p f)

  private
    through : ∀ d k (w g : Term → Term) →
      (∀ {x y} → x ⇒ y → w x ⇒ w y) → (∀ {x y} → X.Across x y → X.Across (w x) (w y)) →
      (∀ a t → (g t [ a ]) ≡ w (sub (liftS d (single a)) t)) →
      ∀ {t u} → Via (below d k) t u → Via k (w t) (w u)
    through d k w g r s fit (plain e) = plain (D.mapBoth w r s e)
    through d k w g r s fit (plug {x} {y} t e) = retarget (restore x) (restore y) (plug (g hole) e)
      where
        hole = ren (exchange d) t
        restore : ∀ a → (g hole [ raise k a ]) ≡ w (t [ raise (below d k) a ])
        restore a = fit (raise k a) hole ∙ cong w (put d k a t)
    through d k w g r s fit (back e) = back (through d k w g r s fit e)
    through d k w g r s fit (chain p q) = chain (through d k w g r s fit p) (through d k w g r s fit q)

  data Rows (k : Nat) : ∀ {ds} → Fields ds → Fields ds → Set where
    empty : Rows k end end
    more : ∀ {d ds t u} {ts us : Fields ds} → Via (below d k) t u → Rows k ts us →
           Rows k (_▹_ {d} t ts) (u ▹ us)

  private
    fields : ∀ {ds k} {ts us : Fields ds} (w g : Fields ds → Term) →
      (∀ {xs ys} → xs ⇒ᶠ ys → w xs ⇒ w ys) → (∀ {xs ys} → X.Pairs xs ys → X.Across (w xs) (w ys)) →
      (∀ a xs → (g xs [ a ]) ≡ w (subFields (single a) xs)) → Rows k ts us → Via k (w ts) (w us)
    fields w g r s fit empty = exact refl
    fields {k = k} w g r s fit (more {d} {u = u} {ts} p ps) = chain
      (through d k (λ y → w (y ▹ ts)) (λ y → g (y ▹ renFields suc ts))
        (λ h → r (h ▸ stayFields ts)) (λ h → s (h X.∥ X.unchanged-fields ts))
        (λ a y → fit a (y ▹ renFields suc ts) ∙ cong (λ ys → w (sub (liftS d (single a)) y ▹ ys))
          (dropFields a ts)) p)
      (fields (λ ys → w (u ▹ ys)) (λ ys → g (ren (liftR d suc) u ▹ ys))
        (λ h → r (stay u ▸ h)) (λ h → s (X.unchanged u X.∥ h))
        (λ a ys → fit a (ren (liftR d suc) u ▹ ys) ∙ cong (λ v → w (v ▹ subFields (single a) ys))
          (drop d a u)) ps)

  node′ : ∀ {k f ts us} → Rows k ts us → Via k (node f ts) (node f us)
  node′ {f = f} = fields (node f) (node f) keep X.node′ (λ _ _ → refl)

  application : ∀ {k f g a b} → Via k f g → Via k a b → Via k (App f a) (App g b)
  application p q = node′ (more p (more q empty))

  raised : ∀ {k t u} → Via k t u → Via (suc k) (ren suc t) (ren suc u)
  raised {t = t} {u} p = retarget (D.asRenaming suc t) (D.asRenaming suc u)
    (move {σ = λ i → var (suc i)} (λ _ → refl) p)
