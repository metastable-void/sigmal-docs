{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ArithmeticOverlap where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Nat using (_+_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawTerms true
open import RawConversion true as C using (_⇒_; _⇒ᶠ_; Both; both; Select; pick; first; skip)
import RawExchange true as X
import RawDefinitions true as D
import ArithmeticContexts as H
open H using (below; Fixed)
open import ArithmeticParallel using (module Steps)

module With (Rule : Term → Term → Set) where
  open Steps Rule
  open H.Closure Rule

  -- Move the two ends of a parallel step together. Both substitutions
  -- must leave every earlier declaration at its prescribed index.
  module Map {E : Set} (w : Traversal E) (outerId : ∀ x → Traversal.under w outer x ≡ x)
    (Moves : Nat → Nat → E → E → Set)
    (point : ∀ {k j x y} → Moves k j x y → ∀ i → Step j (Traversal.at w x i) (Traversal.at w y i))
    (lift : ∀ d {k j x y} → Moves k j x y → Moves (below d k) (below d j)
      (Traversal.under w d x) (Traversal.under w d y))
    (left : ∀ {k j x y} → Moves k j x y → Fixed k j (Traversal.at w x))
    (right : ∀ {k j x y} → Moves k j x y → Fixed k j (Traversal.at w y))
    (carry : ∀ {k j x y t u} → Moves k j x y → Via k t u → Via j (walk w x t) (walk w x u)) where

    mutual
      term : ∀ {k j x y t u} → Moves k j x y → Step k t u → Step j (walk w x t) (walk w y u)
      term p (atom {i}) = point p i
      term p (keep ps) = keep (children p ps)
      term {x = x} {y} p (initial refl refl q m z h b) with carry p q
      ... | eq rewrite outerId x | outerId x | outerId x | outerId x
                     | left p 9 | left p 11 =
        initial refl refl eq (term p m) (term p z) (term p h) (term p b)
      term {x = x} {y} p (advance refl refl q m z h b n) with carry p q
      ... | eq rewrite outerId x | outerId x | outerId x | outerId x | outerId x
                     | outerId y | outerId y | outerId y | outerId y | outerId y | left p 9 | left p 10 | right p 9 =
        advance refl refl eq (term p m) (term p z) (term p h) (term p b) (term p n)
      term {x = x} {y} p (plus refl refl q m z h b n) with carry p q
      ... | eq rewrite outerId x | outerId x | outerId x | outerId x
                     | outerId y | left p 5 | left p 7 =
        plus refl refl eq (term p m) (term p z) (term p h) (term p b) (term p n)
      term {x = x} {y} p (minus refl refl q m z h b n) with carry p q
      ... | eq rewrite outerId x | outerId x | outerId x | outerId x
                     | outerId y | left p 5 | left p 6 =
        minus refl refl eq (term p m) (term p z) (term p h) (term p b) (term p n)

      children : ∀ {k j x y ds} {ts us : Fields ds} → Moves k j x y → Children k ts us →
                 Children j (walkFields w x ts) (walkFields w y us)
      children p done = done
      children p (_▸_ {d} h hs) = term (lift d p) h ▸ children p hs

  private
    data Renames (k j : Nat) : Ren → Ren → Set where
      fixed : ∀ {ρ} → (∀ i → ρ (k + i) ≡ j + i) → Renames k j ρ ρ

    underRen : ∀ d {k j ρ τ} → Renames k j ρ τ → Renames (below d k) (below d j) (liftR d ρ) (liftR d τ)
    underRen outer p = p
    underRen inner (fixed p) = fixed (λ i → cong suc (p i))

    viaRen : ∀ {k j ρ τ t u} → Renames k j ρ τ → Via k t u → Via j (ren ρ t) (ren ρ u)
    viaRen {ρ = ρ} {t = t} {u} (fixed p) e =
      retarget (D.asRenaming ρ t) (D.asRenaming ρ u) (move {σ = λ i → var (ρ i)} (λ i → cong var (p i)) e)

    module Rename = Map names (λ _ → refl) Renames (λ { (fixed p) i → atom }) underRen
      (λ { (fixed p) i → cong var (p i) }) (λ { (fixed p) i → cong var (p i) }) viaRen

  record Related (k j : Nat) (σ τ : Sub) : Set where
    constructor related
    field
      source : Fixed k j σ
      target : Fixed k j τ
      atVar : ∀ i → Step j (σ i) (τ i)
  open Related

  liftSub : ∀ d {k j σ τ} → Related k j σ τ →
            Related (below d k) (below d j) (liftS d σ) (liftS d τ)
  source (liftSub d p) = H.under d (source p)
  target (liftSub d p) = H.under d (target p)
  atVar (liftSub outer p) i = atVar p i
  atVar (liftSub inner p) zero = atom
  atVar (liftSub inner p) (suc i) = Rename.term (fixed (λ _ → refl)) (atVar p i)

  module Subst = Map terms (λ _ → refl) Related atVar liftSub source target (λ p → move (source p))

  singleStep : ∀ {k t u a b} → Step (suc k) t u → Step k a b → Step k (t [ a ]) (u [ b ])
  singleStep {a = a} {b} p q = Subst.term {x = single a} {single b}
    (related (λ _ → refl) (λ _ → refl) (λ { zero → q ; (suc _) → atom })) p

  Square : (Term → Term → Set) → (Term → Term → Set) → Term → Term → Set
  Square P Q x y = Σ Term (λ t → Both (P x t) (Q y t))

  select : ∀ {k i ks xs ys} (p : Select i ks) → Children k xs ys → Step k (pick p xs) (pick p ys)
  select (first _ _) (p ▸ ps) = p
  select (skip _ s) (_ ▸ ps) = select s ps

  pattern cAp f x = C.keep (f C.▸ x C.▸ C.done)
  pattern cCall m z h x = cAp (cAp (cAp (cAp C.atom m) z) h) x
  pattern cData b n = cAp (cAp C.atom b) n

  reduce : ∀ {k t u} → t ⇒ u → Via k t u
  reduce p = plain (X.reduces (C.step p))

  -- An ordinary contraction can duplicate a term that takes an arithmetic step.
  mutual
    raw : ∀ {k t u v} → Step k t u → t ⇒ v → Square _⇒_ (Step k) u v
    raw atom C.atom = _ , both C.atom atom
    raw (keep ps) (C.keep qs) with rawAll ps qs
    ... | _ , both a b = _ , both (C.keep a) (keep b)
    raw (keep (keep (_ ▸ _ ▸ p ▸ done) ▸ r ▸ done)) (C.beta q s) with raw p q | raw r s
    ... | _ , both a b | _ , both c d = _ , both (C.beta a c) (singleStep b d)
    raw (keep (_ ▸ r ▸ p ▸ done)) (C.zeta s q) with raw p q | raw r s
    ... | _ , both a b | _ , both c d = _ , both (C.zeta c a) (singleStep b d)
    raw (keep (keep (_ ▸ ps) ▸ done)) (C.projectβ s qs) with rawAll ps qs
    ... | _ , both a b = _ , both (C.projectβ s a) (select s b)
    raw (initial i j e m z h b) (cCall m′ z′ h′ (cAp C.atom b′))
      with raw m m′ | raw z z′ | raw h h′ | raw b b′
    ... | _ , both m₁ m₂ | _ , both z₁ z₂ | _ , both h₁ h₂ | _ , both b₁ b₂ =
      _ , both z₁
        (initial i j (residual e (reduce (cCall m′ z′ h′ (cAp C.atom b′)))
          (reduce z′)) m₂ z₂ h₂ b₂)
    raw (advance i j e m z h b n) (cCall m′ z′ h′ (cData b′ n′))
      with raw m m′ | raw z z′ | raw h h′ | raw b b′ | raw n n′
    ... | _ , both m₁ m₂ | _ , both z₁ z₂ | _ , both h₁ h₂ | _ , both b₁ b₂ | _ , both n₁ n₂ =
      _ , both (cAp (cAp h₁ n₁) (cCall m₁ z₁ h₁ n₁))
        (advance i j (residual e (reduce (cCall m′ z′ h′ (cData b′ n′)))
          (reduce (cAp (cAp h′ n′) (cCall m′ z′ h′ n′)))) m₂ z₂ h₂ b₂ n₂)
    raw (plus i j e m z h b n) (cCall m′ z′ h′ (cData b′ n′))
      with raw m m′ | raw z z′ | raw h h′ | raw b b′ | raw n n′
    ... | _ , both m₁ m₂ | _ , both z₁ z₂ | _ , both h₁ h₂ | _ , both b₁ b₂ | _ , both n₁ n₂ =
      _ , both (cAp z₁ n₁)
        (plus i j (residual e (reduce (cCall m′ z′ h′ (cData b′ n′)))
          (reduce (cAp z′ n′))) m₂ z₂ h₂ b₂ n₂)
    raw (minus i j e m z h b n) (cCall m′ z′ h′ (cData b′ n′))
      with raw m m′ | raw z z′ | raw h h′ | raw b b′ | raw n n′
    ... | _ , both m₁ m₂ | _ , both z₁ z₂ | _ , both h₁ h₂ | _ , both b₁ b₂ | _ , both n₁ n₂ =
      _ , both (cAp h₁ n₁)
        (minus i j (residual e (reduce (cCall m′ z′ h′ (cData b′ n′)))
          (reduce (cAp h′ n′))) m₂ z₂ h₂ b₂ n₂)

    rawAll : ∀ {k ds} {ts us vs : Fields ds} → Children k ts us → ts ⇒ᶠ vs →
      Σ (Fields ds) (λ ws → Both (us ⇒ᶠ ws) (Children k vs ws))
    rawAll done C.done = _ , both C.done done
    rawAll (p ▸ ps) (q C.▸ qs) with raw p q | rawAll ps qs
    ... | _ , both a b | _ , both c d = _ , both (a C.▸ c) (b ▸ d)

  swap : ∀ {k js ks xs ys} (s : X.Swap js ks) → Children k xs ys → Children k (X.swap s xs) (X.swap s ys)
  swap (X.adjacent _) (p ▸ q ▸ ps) = q ▸ p ▸ ps
  swap (X.after s) (p ▸ ps) = p ▸ swap s ps

  pattern xAp f x = X.node′ (f X.∥ x X.∥ X.nil)
  pattern xCall m z h x = xAp (xAp (xAp (xAp X.leaf m) z) h) x
  pattern xData b n = xAp (xAp X.leaf b) n

  permute : ∀ {k t u} → X.Across t u → Via k t u
  permute p = plain (X.swaps p)

  mutual
    order : ∀ {k t u v} → Step k t u → X.Across t v → Square X.Across (Step k) u v
    order atom X.leaf = _ , both X.leaf atom
    order (keep ps) (X.node′ qs) with orderAll ps qs
    ... | _ , both a b = _ , both (X.node′ a) (keep b)
    order (keep (p ▸ ps)) (X.exchange s q qs) with order p q | orderAll ps qs
    ... | _ , both a b | _ , both c d = _ , both (X.exchange s a c) (keep (b ▸ swap s d))
    order (initial i j e m z h b) (xCall m′ z′ h′ (xAp X.leaf b′))
      with order m m′ | order z z′ | order h h′ | order b b′
    ... | _ , both m₁ m₂ | _ , both z₁ z₂ | _ , both h₁ h₂ | _ , both b₁ b₂ =
      _ , both z₁
        (initial i j (residual e (permute (xCall m′ z′ h′ (xAp X.leaf b′)))
          (permute z′)) m₂ z₂ h₂ b₂)
    order (advance i j e m z h b n) (xCall m′ z′ h′ (xData b′ n′))
      with order m m′ | order z z′ | order h h′ | order b b′ | order n n′
    ... | _ , both m₁ m₂ | _ , both z₁ z₂ | _ , both h₁ h₂ | _ , both b₁ b₂ | _ , both n₁ n₂ =
      _ , both (xAp (xAp h₁ n₁) (xCall m₁ z₁ h₁ n₁))
        (advance i j (residual e (permute (xCall m′ z′ h′ (xData b′ n′)))
          (permute (xAp (xAp h′ n′) (xCall m′ z′ h′ n′)))) m₂ z₂ h₂ b₂ n₂)
    order (plus i j e m z h b n) (xCall m′ z′ h′ (xData b′ n′))
      with order m m′ | order z z′ | order h h′ | order b b′ | order n n′
    ... | _ , both m₁ m₂ | _ , both z₁ z₂ | _ , both h₁ h₂ | _ , both b₁ b₂ | _ , both n₁ n₂ =
      _ , both (xAp z₁ n₁)
        (plus i j (residual e (permute (xCall m′ z′ h′ (xData b′ n′)))
          (permute (xAp z′ n′))) m₂ z₂ h₂ b₂ n₂)
    order (minus i j e m z h b n) (xCall m′ z′ h′ (xData b′ n′))
      with order m m′ | order z z′ | order h h′ | order b b′ | order n n′
    ... | _ , both m₁ m₂ | _ , both z₁ z₂ | _ , both h₁ h₂ | _ , both b₁ b₂ | _ , both n₁ n₂ =
      _ , both (xAp h₁ n₁)
        (minus i j (residual e (permute (xCall m′ z′ h′ (xData b′ n′)))
          (permute (xAp h′ n′))) m₂ z₂ h₂ b₂ n₂)

    orderAll : ∀ {k ds} {ts us vs : Fields ds} → Children k ts us → X.Pairs ts vs →
      Σ (Fields ds) (λ ws → Both (X.Pairs us ws) (Children k vs ws))
    orderAll done X.nil = _ , both X.nil done
    orderAll (p ▸ ps) (q X.∥ qs) with order p q | orderAll ps qs
    ... | _ , both a b | _ , both c d = _ , both (a X.∥ c) (b ▸ d)
