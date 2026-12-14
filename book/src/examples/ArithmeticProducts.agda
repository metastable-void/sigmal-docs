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
import ArithmeticFunctions as L
import RawExchange true as X
open import ArithmeticScope using (placed; Prefix; module With)
open import PreludeExports using (shift)
open import ArithmeticContexts using (raise; module Closure)
open import ArithmeticParallel using (module Steps)
open import ArithmeticConfluence using (module Combined)

-- Expand local definitions, leaving all prelude parameters in place.
expand : F.Term → Term
expand t = sub (D.expand A.site) (A.here t)

data Rule (Law : F.Term → F.Term → Set) : Term → Term → Set where
  root : ∀ {t u} → Law t u → Rule Law (expand t) (expand u)

Fits : (F.Term → F.Term → Set) → Set
Fits Law = ∀ k {t u} → Rule Law t u → Steps.Step (Rule Law) k (raise k t) (raise k u)

module Match (Law : F.Term → F.Term → Set) where
  open Closure (Rule Law)
  open Steps (Rule Law) using (Step)
  module R = Steps (Rule Law)

  -- The heads and branches must agree with the installed equations after expansion.
  fixed : ∀ k {x y} → A.Equation x y → Via k (raise k (expand x)) (raise k (expand y)) →
          Step k (raise k (expand x)) (raise k (expand y))
  fixed k (A.atZero _) p = R.initial refl refl p
    (R.stay _) (R.stay _) (R.stay _) (R.stay _)
  fixed k (A.atNext _) p = R.advance refl refl p
    (R.stay _) (R.stay _) (R.stay _) (R.stay _) (R.stay _)
  fixed k (A.atPos _) p = R.plus refl refl p
    (R.stay _) (R.stay _) (R.stay _) (R.stay _) (R.stay _)
  fixed k (A.atNeg _) p = R.minus refl refl p
    (R.stay _) (R.stay _) (R.stay _) (R.stay _) (R.stay _)

roots : Fits A.Equation
roots k p@(root e) = Match.fixed A.Equation k e (Closure.plug (var 0) p)

module Functions where
  open Closure (Rule L.Law)
  open Steps (Rule L.Law) using (Step; _▸_; done; keep)
  module R = Steps (Rule L.Law)

  -- Apply both functions to the new variable to recover the equation under the binder.
  fresh : ∀ {k A B} t → Via (suc k) (App (ren suc (Lam A B t)) (var 0)) t
  fresh t = chain (plain (X.reduces (step (beta (stay _) (stay _)))))
    (exact (subRen (single (var 0)) (liftR inner suc) var undo t ∙ subId var (λ _ → refl) t))
    where
      undo : ∀ i → single (var 0) (liftR inner suc i) ≡ var i
      undo zero = refl
      undo (suc i) = refl

  descend : ∀ {k A B t u} → Via k (Lam A B t) (Lam A B u) →
    (Via (suc k) t u → Step (suc k) t u) → Step k (Lam A B t) (Lam A B u)
  descend {A = A} {B} {t} {u} p f = keep (R.stay A ▸ R.stay B ▸
    f (chain (back (fresh {A = A} {B} t)) (chain (application (raised p) (exact refl)) (fresh {A = A} {B} u))) ▸ done)

  pairs : Fits L.Law
  pairs k p@(root (L.fixed q)) = Match.fixed L.Law k q (plug (var 0) p)
  pairs k p@(root L.initial) = descend (plug (var 0) p) λ a → descend a λ b → descend b λ c →
    R.initial refl refl c (R.stay _) (R.stay _) (R.stay _) (R.stay _)
  pairs k p@(root L.advance) = descend (plug (var 0) p) λ a → descend a λ b → descend b λ c → descend c λ d →
    R.advance refl refl d (R.stay _) (R.stay _) (R.stay _) (R.stay _) (R.stay _)
  pairs k p@(root L.positive) = descend (plug (var 0) p) λ a →
    R.plus refl refl a (R.stay _) (R.stay _) (R.stay _) (R.stay _) (R.stay _)
  pairs k p@(root L.negative) = descend (plug (var 0) p) λ a →
    R.minus refl refl a (R.stay _) (R.stay _) (R.stay _) (R.stay _) (R.stay _)

private
  first : ∀ t → t ≡ raise 0 t
  first t = sym (subId var (λ _ → refl) t) ∙ D.asRenaming (0 +_) t

  up : ∀ k t → ren suc (raise k t) ≡ raise (suc k) t
  up k t = renRen suc (k +_) (suc k +_) (λ _ → refl) t

  entry : ∀ k Γ → Prefix k Γ → ∀ i → D.expand (env Γ) (k + i) ≡ raise k (D.expand A.site i)
  entry zero Γ refl i = first _
  entry (suc k) (param Γ _) p i = cong (ren suc) (entry k Γ p i) ∙ up k (D.expand A.site i)
  entry (suc k) (local Γ _ _) p i = cong (ren suc) (entry k Γ p i) ∙ up k (D.expand A.site i)

module Using (Law : F.Term → F.Term → Set) (match : Fits Law) where
  open With Law using (Compare; recover; scoped)
  open Closure (Rule Law)
  module Join = Combined (Rule Law) match

  module At (k : Nat) (Γ : Context) (p : Prefix k Γ) where
    σ = D.expand (env Γ)
    module C = A.Closure Law (env Γ) (placed k)

    -- Beta conversion fills every occurrence of variable zero, even under binders.
    fill : ∀ t {x y} → C.Compare (env Γ) x y → C.Compare (env Γ) (t [ x ]) (t [ y ])
    fill t {x} {y} q = C.trans (C.reverse (apply x))
      (C.trans (C.app (C.ordinary (D.raw (D.equality refl))) q) (apply y))
      where
        apply : ∀ a → C.Compare (env Γ) (App (Lam (U 0) (U 0) t) a) (t [ a ])
        apply a = C.ordinary (D.raw (step (beta (stay t) (stay a))))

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
    out (plug t (root {x} {y} q)) = fill t
      (C.trans (C.reverse (C.ordinary (original x))) (C.trans (C.generated q) (C.ordinary (original y))))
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

open Using A.Equation roots public
module Extended = Using L.Law Functions.pairs
