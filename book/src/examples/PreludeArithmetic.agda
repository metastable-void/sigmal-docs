{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module PreludeArithmetic where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Nat using (_+_)
open import Agda.Builtin.Maybe using (just)
open import RawTerms true
open import RawConversion true using (U; equal; Neutral; variableHead; applied)
open import RawTyping true using (Context; param; local; nil; env; _⊢_∶_; substitute; module Assigns)
import RawDefinitions true as D
import RawExchange true as X
import FunctionTerms as F
import ArithmeticConversion as A
import ArithmeticSeparation as S
import RationalWitness as W
open import RationalLiteral using (Canonical)
open import TargetEmbedding using (embed)
open import PreludeExports using (before; shift; earlier)

-- Discard newer slots only in the untyped comparison. A new parameter can
-- take any raw term. A local definition must still agree with its body.
drop : Nat → Context → Sub
drop zero Γ = var
drop (suc k) nil = var
drop (suc k) (param Γ A) = consSub (U 0) (drop k Γ)
drop (suc k) (local Γ A v) = consSub (sub (drop k Γ) v) (drop k Γ)

keep : ∀ k Γ {Δ} → before k Γ ≡ just Δ → ∀ i → drop k Γ (k + i) ≡ var i
keep zero Γ refl i = refl
keep (suc k) (param Γ A) p i = keep k Γ p i
keep (suc k) (local Γ A v) p i = keep k Γ p i

respects : ∀ k Γ {Δ} → before k Γ ≡ just Δ → D.Respects (env Γ) (env Δ) (drop k Γ)
respects zero Γ refl {v = v} q = D.trans (D.unfold q) (D.raw (D.equality (sym (subId var (λ _ → refl) v))))
respects (suc k) (param Γ A) p (D.pastVar {v = v} q)
  rewrite subRen (drop (suc k) (param Γ A)) suc (drop k Γ) (λ _ → refl) v = respects k Γ p q
respects (suc k) (local Γ A v) p D.newest
  rewrite subRen (drop (suc k) (local Γ A v)) suc (drop k Γ) (λ _ → refl) v = D.raw equal
respects (suc k) (local Γ A v) p (D.pastDef {v = w} q)
  rewrite subRen (drop (suc k) (local Γ A v)) suc (drop k Γ) (λ _ → refl) w = respects k Γ p q

-- Moving a comparison requires both the ordinary definitions and the
-- installed equations to have the same images in the destination.
module Transport {a b : D.Env} {f g : F.Term → Term} (σ : Sub)
    (defs : D.Respects a b σ) (place : ∀ t → sub σ (f t) ≡ g t) where
  module From = A.Closure a f
  module To = A.Closure b g

  ordinary : ∀ {e t u} → e ≡ a → D.In e t u → To.Compare b (sub σ t) (sub σ u)
  ordinary refl p = To.ordinary (D.substIn σ defs p)

  move : ∀ {e t u} → e ≡ a → From.Compare e t u → To.Compare b (sub σ t) (sub σ u)
  move eq (From.ordinary p) = ordinary eq p
  move eq (From.generated {x} {y} p) rewrite place x | place y = To.generated p
  move eq (From.app p q) = To.app (move eq p) (move eq q)
  move eq (From.reverse p) = To.reverse (move eq p)
  move eq (From.trans p q) = To.trans (move eq p) (move eq q)

open W.Standard using (firstThree; evaluate; yes; returns; accepts; types)

module Later (k : Nat) (Γ : Context) (pfx : before k Γ ≡ just A.Δ) where
  σ = shift k
  ρ = drop k Γ
  m = earlier k Γ pfx

  restore : ∀ t → sub ρ (sub σ t) ≡ t
  restore t = subSub ρ σ var (keep k Γ pfx) t ∙ subId var (λ _ → refl) t

  placed : F.Term → Term
  placed t = sub σ (A.here t)
  module E = A.Closure (env Γ) placed
  module Up = Transport {A.site} {env Γ} {A.here} {placed} σ (Assigns.equations m) (λ _ → refl)
  module Down = Transport {env Γ} {A.site} {placed} {A.here} ρ (respects k Γ pfx) (λ t → restore (A.here t))
  open W.Extend {E.Compare} E.ordinary public

  cast : ∀ {t A B} → A ≡ B → Γ J.⊢ t ∶ A → Γ J.⊢ t ∶ B
  cast refl p = p

  applyAt : ∀ {h A B x C D} →
    A.Δ ⊢ h ∶ Pi A B → A.Δ ⊢ A ∶ U 0 → A.Δ ⊢ x ∶ C → A.Compare A.site C A → B [ x ] ≡ D →
    Γ J.⊢ sub σ (App h x) ∶ sub σ D
  applyAt {B = B} {x} f a w e r =
    cast (sym (subSingle σ B x) ∙ cong (sub σ) r)
      (J.apply′ (copy (substitute m f)) (J.convert (copy (substitute m w))
        (copy (substitute m a)) (Up.move refl e)))

  build : ∀ p q → Canonical p q → Γ J.⊢ sub σ (S.literal p q) ∶ sub σ (embed W.rat)
  build p q c = applyAt (firstThree p q) (W.left (types (evaluate p q)))
    (accepts p q c) (A.under (evaluate p q)) returns

  -- Compare arbitrary proposed types after sending the suffix back into the
  -- earlier model. On old terms the two substitutions cancel exactly.
  image : Sub
  image i = sub S.θ (ρ i)
  fuse : ∀ t → sub S.θ (sub ρ t) ≡ sub image t
  fuse = subSub S.θ ρ image (λ _ → refl)

  sound : ∀ {t u} → E.Compare (env Γ) t u → X.Converts (sub image t) (sub image u)
  sound {t} {u} e = X.follows (X.reduces (D.equality (sym (fuse t))))
    (X.follows (S.interpret refl (Down.move refl e)) (X.reduces (D.equality (fuse u))))

  module Calls = S.Spines Γ image {E.Compare} {E.Compare} sound sound

  old : ∀ t → sub image (sub σ t) ≡ sub S.θ t
  old t = sym (fuse (sub σ t)) ∙ cong (sub S.θ) (restore t)

  domain : ∀ {h x A B C E} → Neutral (sub σ h) → Neutral (sub σ x) →
    A.Δ ⊢ h ∶ Pi A B → A.Δ ⊢ x ∶ C → Γ J.⊢ sub σ (App h x) ∶ E → C S.~ A
  domain {A = A} {C = C} nf nx f x t = X.follows (X.reduces (D.equality (sym (old C))))
    (X.follows (Calls.domain nf nx (copy (substitute m f)) (copy (substitute m x)) t) (X.reduces (D.equality (old A))))

  necessary : ∀ p q {B} → Γ J.⊢ sub σ (S.literal p q) ∶ B → Canonical p q
  necessary p q t = S.fromDomain p q
    (domain (applied (applied (applied (variableHead (k + 0)))))
      (applied (applied (variableHead (k + 2)))) (firstThree p q) yes t)
