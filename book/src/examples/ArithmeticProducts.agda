{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ArithmeticProducts where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Nat using (_+_)
open import RawTerms true
open import RawConversion true using (U; both; Both; beta; step; stay; Empty)
open import RawTyping true using (Context; param; local; env)
import RawDefinitions true as D
import FunctionTerms as F
import ArithmeticConversion as A
open import ArithmeticScope using (placed; Prefix; Compare; recover; scoped)
open import PreludeExports using (shift)
open import ArithmeticContexts using (raise; module Closure)
open import ArithmeticParallel using (module Steps)
open import ArithmeticConfluence using (module Combined)

-- Expand local definitions, leaving all prelude parameters in place.
expand : F.Term → Term
expand t = sub (D.expand A.site) (A.here t)

data Rule : Term → Term → Set where
  root : ∀ {t u} → A.Equation t u → Rule (expand t) (expand u)

open Closure Rule
module R = Steps Rule

-- The installed heads and the two branches of the signed eliminator
-- must agree with the equations definitionally, after expansion.
roots : ∀ k {t u} → Rule t u → R.Step k (raise k t) (raise k u)
roots k p@(root (A.atZero _)) = R.initial refl refl (plug (var 0) p)
  (R.stay _) (R.stay _) (R.stay _) (R.stay _)
roots k p@(root (A.atNext _)) = R.advance refl refl (plug (var 0) p)
  (R.stay _) (R.stay _) (R.stay _) (R.stay _) (R.stay _)
roots k p@(root (A.atPos _)) = R.plus refl refl (plug (var 0) p)
  (R.stay _) (R.stay _) (R.stay _) (R.stay _) (R.stay _)
roots k p@(root (A.atNeg _)) = R.minus refl refl (plug (var 0) p)
  (R.stay _) (R.stay _) (R.stay _) (R.stay _) (R.stay _)

module Join = Combined Rule roots

private
  first : ∀ t → t ≡ raise 0 t
  first t = sym (subId var (λ _ → refl) t) ∙ D.asRenaming (0 +_) t

  up : ∀ k t → ren suc (raise k t) ≡ raise (suc k) t
  up k t = renRen suc (k +_) (suc k +_) (λ _ → refl) t

  entry : ∀ k Γ → Prefix k Γ → ∀ i → D.expand (env Γ) (k + i) ≡ raise k (D.expand A.site i)
  entry zero Γ refl i = first _
  entry (suc k) (param Γ _) p i = cong (ren suc) (entry k Γ p i) ∙ up k (D.expand A.site i)
  entry (suc k) (local Γ _ _) p i = cong (ren suc) (entry k Γ p i) ∙ up k (D.expand A.site i)

module At (k : Nat) (Γ : Context) (p : Prefix k Γ) where
  σ = D.expand (env Γ)
  module C = A.Closure A.Equation (env Γ) (placed k)

  image : ∀ x → sub σ (placed k x) ≡ raise k (expand x)
  image x = subSub σ (shift k) (λ i → raise k (D.expand A.site i)) (entry k Γ p) (A.here x)
    ∙ sym (renSub (k +_) (D.expand A.site) (λ i → raise k (D.expand A.site i)) (λ _ → refl) (A.here x))

  ordinary : ∀ {e t u} → e ≡ env Γ → D.In e t u → Via k (sub σ t) (sub σ u)
  ordinary refl q = plain (D.fullExpansion q)

  into : ∀ {e t u} → e ≡ env Γ → C.Compare e t u → Via k (sub σ t) (sub σ u)
  into r (C.ordinary q) = ordinary r q
  into r (C.generated {x} {y} q) = retarget (sym (image x)) (sym (image y)) (plug (var 0) (root q))
  into r (C.app a b) = application (into r a) (into r b)
  into r (C.reverse q) = back (into r q)
  into r (C.trans a b) = chain (into r a) (into r b)

  original : ∀ x → D.In (env Γ) (placed k x) (raise k (expand x))
  original x = D.trans (D.termExpansion (env Γ) (placed k x)) (D.raw (D.equality (image x)))

  -- A template is an ordinary lambda application on each side.
  out : ∀ {t u} → Via k t u → C.Compare (env Γ) t u
  out (plain q) = C.ordinary (D.direct q)
  out (plug t (root {x} {y} q)) =
    C.trans (C.reverse (apply x)) (C.trans (C.app (C.ordinary (D.raw (D.equality refl))) pair) (apply y))
    where
      apply : ∀ a → C.Compare (env Γ) (App (Lam (U 0) (U 0) t) (raise k (expand a))) (t [ raise k (expand a) ])
      apply a = C.ordinary (D.raw (step (beta (stay t) (stay _))))
      pair = C.trans (C.reverse (C.ordinary (original x))) (C.trans (C.generated q) (C.ordinary (original y)))
  out (back q) = C.reverse (out q)
  out (chain a b) = C.trans (out a) (out b)

  forward : ∀ {t u} → Compare (env Γ) t u → Via k (sub σ t) (sub σ u)
  forward q = into refl (recover k Γ p q)

  restore : ∀ {t u} → Via k (sub σ t) (sub σ u) → Compare (env Γ) t u
  restore {t} {u} q = scoped k Γ p refl (C.trans (C.ordinary (D.termExpansion _ t))
    (C.trans (out q) (C.reverse (C.ordinary (D.termExpansion _ u)))))

products : ∀ k Γ → Prefix k Γ → ∀ {A B P Q} → Compare (env Γ) (Pi A B) (Pi P Q) →
  Both (Compare (env Γ) A P) (Compare (D.assume (env Γ)) B Q)
products k Γ p {A} {B} {P} {Q} q = convert (Join.products (At.forward k Γ p {Pi A B} {Pi P Q} q))
  where
    σ = D.expand (env Γ)
    τ = D.expand (D.assume (env Γ))
    convert : Both (Via k (sub σ A) (sub σ P)) (Via (suc k) (sub τ B) (sub τ Q)) →
              Both (Compare (env Γ) A P) (Compare (D.assume (env Γ)) B Q)
    convert (both a b) = both (At.restore k Γ p {A} {P} a) (At.restore (suc k) (param Γ A) p {B} {Q} b)

levels : ∀ k Γ → Prefix k Γ → ∀ {i j} → Compare (env Γ) (U i) (U j) → i ≡ j
levels k Γ p q = Join.levels (At.forward k Γ p q)

productNotUniverse : ∀ k Γ → Prefix k Γ → ∀ {A B i} → Compare (env Γ) (Pi A B) (U i) → Empty
productNotUniverse k Γ p q = Join.productNotUniverse (At.forward k Γ p q)
