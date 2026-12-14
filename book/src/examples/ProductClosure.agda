{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ProductClosure where

open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import FunctionTerms using (_≡_; refl; cong; sym; _∙_)
open import NaturalNormalForms using (Context; empty; nat; here; there)
open import NaturalEvaluation using (Term; var; z)
open import NaturalConversion using (Map; terms; walk; cons; lift)
import NaturalConversion as C
open import OpenNaturalConversion using (nf; nfEq; subEq; normalize; result; sameTerm)
open import JointNaturalLevels using (More; module Products)
import JointNaturalLevels as J
import RecursiveLevels as R
import LevelModel as L
open Products using (shift)
open import JointLevelComparison using (mapDecision)
import FunctionConversion
open import FunctionChecking using (Decide; yes; no)

private variable
  Γ Δ Θ : Context

module Fusion = C.AfterSub terms refl C.shiftSub

normal : (t : Term Γ nat) → nf t C.≈ t
normal t with normalize t
... | result v p = C.flip p

finiteSub : (σ : Map Term Γ Δ) (k : Term Γ nat) →
            nf (walk terms σ (nf k)) ≡ nf (walk terms σ k)
finiteSub σ k = nfEq (subEq σ (normal k))

weaken : ∀ {A} (t : Term Γ A) → walk terms shift t ≡ C.walk C.names there t
weaken t = sym (C.AfterRename.fusion terms {σ = var} {τ = there} {υ = shift} (λ _ → refl) t)
           ∙ C.identitySub (λ _ → refl) (C.walk C.names there t)

pairFusion : {σ : Map Term Δ Θ} {τ : Map Term Γ Δ} {υ : Map Term Γ Θ} →
             Fusion.Law σ τ υ → ∀ l → J.replay σ (J.replay τ l) ≡ J.replay υ l
pairFusion {σ = σ} {τ} p (J.single (R.finite k)) = cong (λ t → J.single (R.finite t))
  (finiteSub σ (walk terms τ k) ∙ cong nf (Fusion.fusion p k))
pairFusion p (J.single R.omega) = refl
pairFusion {σ = σ} {τ} p (J.single (R.supNat t)) = cong J.single
  (sym (R.again σ (R.assign τ t)) ∙ cong R.level (Fusion.fusion (Fusion.under p) t))
pairFusion {σ = σ} {τ} p (J.joint t) =
  sym (J.again σ (J.assign τ t)) ∙ cong J.bound (Fusion.fusion (Fusion.under (Fusion.under p)) t)

atArgument : (σ : Map Term Γ Δ) (a : Term Δ nat) →
             Fusion.Law (cons a var) (lift terms σ) (cons a σ)
atArgument σ a here = refl
atArgument σ a (there x) = C.AfterRename.fusion terms {υ = var} (λ _ → refl) (σ x) ∙
                           C.identitySub (λ _ → refl) (σ x)

data Bound (Γ : Context) : Set where
  base : J.Bound Γ → Bound Γ
  outer : Bound (More Γ) → Bound Γ

pattern single l = base (J.single l)
pattern joint t = base (J.joint t)

private
  equal : (a b : Bound Γ) → Decide (a ≡ b)
  equal (single a) (single b) = mapDecision (λ eq → cong base (cong J.single eq)) (λ { refl → refl })
    (J.Comparison.unary a b)
  equal (single _) (joint _) = no (λ ())
  equal (joint _) (single _) = no (λ ())
  equal (joint t) (joint u) = mapDecision (λ eq → cong base (cong J.joint eq)) (λ { refl → refl }) (sameTerm t u)
  equal (base _) (outer _) = no (λ ())
  equal (outer _) (base _) = no (λ ())
  equal (outer a) (outer b) = mapDecision (cong outer) (λ { refl → refl }) (equal a b)

  -- The second and third inputs are the candidate at zero and its
  -- weakening. Compute them on the same subtree to keep replay structural.
  data Choice {Γ} : Bound (More Γ) → Bound Γ → Bound (More Γ) → Bound Γ → Set where
    ordinary : ∀ l {d w} → Choice (single l) d w (base (Products.close l))
    constant : ∀ {l d w} → l ≡ w → Choice l d w d
    retain : ∀ {l d w} → (l ≡ w → FunctionConversion.Empty) → Choice l d w (outer l)

  test : (l : Bound (More Γ)) (d : Bound Γ) (w : Bound (More Γ)) → Σ (Bound Γ) (Choice l d w)
  test l d w with equal l w
  ... | yes eq = d , constant eq
  ... | no neq = outer l , retain neq

  choose : (l : Bound (More Γ)) (d : Bound Γ) (w : Bound (More Γ)) → Σ (Bound Γ) (Choice l d w)
  choose (single l) d w = _ , ordinary l
  choose l@(joint _) = test l
  choose l@(outer _) = test l

  pick : Bound (More Γ) → Bound Γ → Bound (More Γ) → Bound Γ
  pick l d w = fst (choose l d w)

  restore : Map Term Γ Δ → Map Term (More Γ) (More Δ)
  restore σ = cons z (λ x → walk terms shift (σ x))

replay : Map Term Γ Δ → Bound Γ → Bound Δ
replay σ (base b) = base (J.replay σ b)
replay σ (outer l) = pick (replay (lift terms σ) l) (replay (cons z σ) l) (replay (restore σ) l)

probe : Bound (More Γ) → Bound Γ
probe = replay (cons z var)

close : Bound (More Γ) → Bound Γ
close l = pick l (probe l) (replay shift (probe l))

-- A checked inner bound is unchanged by replay under the identity.
finiteBody : (l : Bound (More Γ)) → replay var l ≡ l → ∀ {k} →
             close l ≡ single (R.finite k) → l ≡ single (R.finite (nf (R.raise k)))
finiteBody {Γ} l h {k} = invert (snd (choose l (probe l) (replay shift (probe l)))) h
  where
  inject : ∀ {a b : J.Bound Γ} → base a ≡ base b → a ≡ b
  inject refl = refl

  invert : ∀ {a b} → Choice a (probe a) (replay shift (probe a)) b → replay var a ≡ a →
           b ≡ single (R.finite k) → a ≡ single (R.finite (nf (R.raise k)))
  invert (ordinary (R.finite t)) stable eq = sym stable ∙ cong (λ v → single (R.finite v))
    (cong nf (C.identitySub (λ _ → refl) t) ∙ nfEq (J.Comparison.readIndex t (inject eq)))
  invert (ordinary R.omega) _ ()
  invert (ordinary (R.supNat t)) stable eq = sym stable ∙ cong (λ v → single v)
    (cong R.level (C.identitySub {σ = lift terms var} (λ { here → refl ; (there _) → refl }) t) ∙
     R.independent (R.raise k) (J.Comparison.independent t (inject eq)))
  invert (constant same) _ eq = same ∙ (cong (replay shift) eq ∙
    cong (λ v → single (R.finite (nf v))) (weaken k))
  invert (retain _) _ ()

private
  coherent : (l : R.Level (More Γ)) → single l ≡ replay shift (probe (single l)) →
             base (Products.close l) ≡ probe (single l)
  coherent l p = cong (λ a → base (Products.close a)) (inject p) ∙
    cong base (Products.independent (R.replay (cons z var) l) ∙
      pairFusion {σ = var} {cons z var} {cons z var} (λ x → C.identitySub (λ _ → refl) _) (J.single l))
    where
    inject : ∀ {a b : R.Level (More _)} → single a ≡ single b → a ≡ b
    inject refl = refl

  drop : (l : Bound (More Γ)) → l ≡ replay shift (probe l) → close l ≡ probe l
  drop l p with choose l (probe l) (replay shift (probe l))
  ... | _ , ordinary a = coherent a p
  ... | _ , constant _ = refl
  ... | _ , retain n with n p
  ...   | ()

  Composes : Bound Γ → Set
  Composes {Γ} l = ∀ {Δ Θ} {σ : Map Term Δ Θ} {τ : Map Term Γ Δ} {υ : Map Term Γ Θ} →
                   Fusion.Law σ τ υ → replay σ (replay τ l) ≡ replay υ l

  module Step (l : Bound (More Γ)) (ih : Composes l) where
    probed : (σ : Map Term Γ Δ) → probe (replay (lift terms σ) l) ≡ replay (cons z σ) l
    probed σ = ih (atArgument σ z)

    restored : (σ : Map Term Γ Δ) →
               replay shift (probe (replay (lift terms σ) l)) ≡ replay (restore σ) l
    restored σ = cong (replay shift) (probed σ) ∙
      ih {σ = shift} {cons z σ} {restore σ} (λ { here → refl ; (there x) → refl })

    opened : (σ : Map Term Γ Δ) → replay σ (outer l) ≡ close (replay (lift terms σ) l)
    opened σ rewrite restored σ | probed σ = refl

    module _ {σ : Map Term Δ Θ} {τ : Map Term Γ Δ} {υ : Map Term Γ Θ} (p : Fusion.Law σ τ υ) where
      raised : replay (lift terms σ) (replay (lift terms τ) l) ≡ replay (lift terms υ) l
      raised = ih (Fusion.under p)

      zero : replay σ (replay (cons z τ) l) ≡ replay (cons z υ) l
      zero = ih {υ = cons z υ} (λ { here → refl ; (there x) → p x })

      shifted : Fusion.Law (lift terms σ) (restore τ) (restore υ)
      shifted here = refl
      shifted (there x) = cong (walk terms (lift terms σ)) (weaken (τ x)) ∙
        (Fusion.under {σ = σ} {τ = τ} {υ = υ} p (there x) ∙ sym (weaken (υ x)))

      resetting : Fusion.Law (restore σ) (lift terms τ) (restore υ)
      resetting here = refl
      resetting (there x) =
        C.AfterRename.fusion terms {σ = restore σ} {τ = there} {υ = λ y → walk terms shift (σ y)}
          (λ _ → refl) (τ x) ∙
        (sym (Fusion.fusion {σ = shift} {τ = σ} {υ = λ y → walk terms shift (σ y)} (λ _ → refl) (τ x)) ∙
         cong (walk terms shift) (p x))

      reset : Fusion.Law (cons z σ) (lift terms τ) (cons z υ)
      reset here = refl
      reset (there x) =
        C.AfterRename.fusion terms {σ = cons z σ} {τ = there} {υ = σ} (λ _ → refl) (τ x) ∙ p x

      samePick : ∀ {a a' : Bound (More Θ)} {b b' w w'} →
                 a ≡ a' → b ≡ b' → w ≡ w' → pick a b w ≡ pick a' b' w'
      samePick refl refl refl = refl

      -- A retained binder can disappear on the next substitution.
      -- Recompute all three inputs to the choice in that case.
      step : ∀ {a b} → a ≡ replay (lift terms τ) l →
             Choice a (replay (cons z τ) l) (replay (restore τ) l) b →
             replay σ b ≡ replay υ (outer l)
      step eq (ordinary k) = cong base (sym (Products.specialize σ k)) ∙
        (cong close (cong (replay (lift terms σ)) eq ∙ raised) ∙ sym (opened υ))
      step refl (constant e) = zero ∙ (sym (probed υ) ∙
        (sym (drop _ (sym raised ∙ (cong (replay (lift terms σ)) e ∙
          (ih shifted ∙ sym (restored υ))))) ∙ sym (opened υ)))
      step refl (retain _) = samePick raised (ih reset) (ih resetting)

    compose : Composes (outer l)
    compose {τ = τ} p = step p refl (snd (choose (replay (lift terms τ) l) (replay (cons z τ) l)
                                                (replay (restore τ) l)))

combine : (l : Bound Γ) → Composes l
combine (base b) p = cong base (pairFusion p b)
combine (outer l) = Step.compose l (combine l)

private
  -- A normalized level may be replayed under the identity substitution.
  opened : (l : Bound (More Γ)) → replay var l ≡ l → replay var (outer l) ≡ close l
  opened l h = Step.opened l (combine l) var ∙ cong close
    (cong (replay (lift terms var)) (sym h) ∙
      (combine l {υ = var} (λ { here → refl ; (there x) → refl }) ∙ h))

specialize : (σ : Map Term Γ Δ) (l : Bound (More Γ)) → replay var l ≡ l →
             replay σ (close l) ≡ close (replay (lift terms σ) l)
specialize σ l h = cong (replay σ) (sym (opened l h)) ∙
  (combine (outer l) {υ = σ} (λ _ → refl) ∙ Step.opened l (combine l) σ)

fixed : (l : Bound (More Γ)) → replay var l ≡ l → replay var (close l) ≡ close l
fixed l h rewrite sym (opened l h) = combine (outer l) {υ = var} (λ _ → refl)

outside : (l : Bound Γ) → close (replay shift l) ≡ replay var l
outside l = drop (replay shift l) (sym (combine l {υ = shift} (λ _ → refl)) ∙
   cong (replay shift) (sym probeShift)) ∙ probeShift
  where
  probeShift : probe (replay shift l) ≡ replay var l
  probeShift = combine l {υ = var} (λ _ → refl)

constantAt : (l : Bound (More Γ)) → l ≡ replay shift (probe l) →
             ∀ a → replay (cons a var) l ≡ probe l
constantAt l p a =
  cong (replay (cons a var)) p ∙
  (combine (probe l) {υ = var} (λ _ → refl) ∙
   (sym (combine (probe l) {σ = cons z var} {shift} {var} (λ _ → refl)) ∙ cong probe (sym p)))

module Meaning {Γ} (σ : Map Term Γ empty) (b : L.Lv) where
  open import FunctionConversion using (Both; both)
  open J.Meaning σ using (allArguments)

  -- Instantiate the bound variable before interpreting the remaining free names.
  data Covers : Bound Γ → Set where
    pair : ∀ {a} → J.Meaning.Covers σ b a → Covers (base a)
    all : ∀ {a} → (∀ n → Covers (replay (cons (C.numeral n) var) a)) → Covers (outer a)

  Every : Bound (More Γ) → Set
  Every l = ∀ n → Covers (replay (cons (C.numeral n) var) l)

  private
    unwrap : ∀ {a} → Covers (base a) → J.Meaning.Covers σ b a
    unwrap (pair h) = h

    cast : ∀ {a c} → a ≡ c → Covers a → Covers c
    cast refl h = h

    valid : ∀ {l a} → Choice l (probe l) (replay shift (probe l)) a →
            Both (Covers a → Every l) (Every l → Covers a)
    valid (ordinary l) with allArguments b l
    ... | both f g = both (λ h n → pair (f (unwrap h) n)) (λ h → pair (g (λ n → unwrap (h n))))
    valid {l} (constant p) = both
      (λ h n → cast (sym (constantAt l p (C.numeral n))) h) (λ h → h 0)
    valid (retain _) = both (λ { (all h) → h }) all

  correct : ∀ l → Both (Covers (close l) → Every l) (Every l → Covers (close l))
  correct l = valid (snd (choose l (probe l) (replay shift (probe l))))
