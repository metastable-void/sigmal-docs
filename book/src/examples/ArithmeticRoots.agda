{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ArithmeticRoots where

open import Agda.Builtin.Bool using (true)
open import RawTerms true
open import RawConversion true using (U; both)
open import RawTyping true using (Context; param; local; lambda; param✓; local✓; let′; Valid; _⊢_∶_;
  apply′; typeFormed; module Formed; productParts; atLevel; unique; convert; substitute)
open import RawDefinitions true using (dropRaised; expandShift)
open import RawChecking true using (argumentAt; callParts; module Applied)

-- Keep the motive as a term. Its applications need not reduce.
infixr 6 _⇒_
_⇒_ : Term → Term → Term
A ⇒ B = Pi A (ren suc B)

up : Term → Term
up = ren suc

result : Term → Term → Term
result N M = Pi N (App (up M) (var 0))

method : Term → Term → Term → Term
method N S M = Pi N (App (up M) (var 0) ⇒ App (up M) (App (up S) (var 0)))

cases : Term → Term → Term → Term → Term
cases N Z S M = App M Z ⇒ method N S M ⇒ result N M

signature : Term → Term → Term → Term
signature N Z S = Pi (Pi N (U 0)) (cases (up N) (up Z) (up S) (var 0))

private
  lift : ∀ σ t → sub (liftS inner σ) (up t) ≡ up (sub σ t)
  lift σ = expandShift σ (liftS inner σ) (λ _ → refl)

  arrow : ∀ σ A B → sub σ (A ⇒ B) ≡ (sub σ A ⇒ sub σ B)
  arrow σ A B = cong (Pi (sub σ A)) (lift σ B)

  mapMethod : ∀ σ N S M → sub σ (method N S M) ≡ method (sub σ N) (sub σ S) (sub σ M)
  mapMethod σ N S M = cong (Pi (sub σ N))
    (arrow (liftS inner σ) (App (up M) (var 0)) (App (up M) (App (up S) (var 0))) ∙
     cong₂ _⇒_ (cong₂ App (lift σ M) refl)
               (cong₂ App (lift σ M) (cong₂ App (lift σ S) refl)))

  mapCases : ∀ σ N Z S M →
    sub σ (cases N Z S M) ≡ cases (sub σ N) (sub σ Z) (sub σ S) (sub σ M)
  mapCases σ N Z S M = arrow σ (App M Z) (method N S M ⇒ result N M) ∙
    cong₂ _⇒_ refl (arrow σ (method N S M) (result N M) ∙
      cong₂ _⇒_ (mapMethod σ N S M) (cong (λ m → Pi (sub σ N) (App m (var 0))) (lift σ M)))

  applyMotive : ∀ N Z S M → (cases (up N) (up Z) (up S) (var 0) [ M ]) ≡ cases N Z S M
  applyMotive N Z S M rewrite mapCases (single M) (up N) (up Z) (up S) (var 0)
                            | dropRaised M N | dropRaised M Z | dropRaised M S = refl

  applyIndex : ∀ S M n →
    ((App (up M) (var 0) ⇒ App (up M) (App (up S) (var 0))) [ n ]) ≡ (App M n ⇒ App M (App S n))
  applyIndex S M n
    rewrite arrow (single n) (App (up M) (var 0)) (App (up M) (App (up S) (var 0)))
          | dropRaised n M | dropRaised n S = refl

  mapSignature : ∀ σ N Z S → sub σ (signature N Z S) ≡ signature (sub σ N) (sub σ Z) (sub σ S)
  mapSignature σ N Z S
    rewrite mapCases (liftS inner σ) (up N) (up Z) (up S) (var 0)
          | lift σ N | lift σ Z | lift σ S = refl

  cast : ∀ {Γ t A B} → A ≡ B → Γ ⊢ t ∶ A → Γ ⊢ t ∶ B
  cast refl p = p

  call : ∀ {Γ f x A} B → Γ ⊢ f ∶ A ⇒ B → Γ ⊢ x ∶ A → Γ ⊢ App f x ∶ B
  call {x = x} B f a = cast (dropRaised x B) (apply′ f a)

  at : ∀ {Γ f x N M} → Γ ⊢ f ∶ result N M → Γ ⊢ x ∶ N → Γ ⊢ App f x ∶ App M x
  at {x = x} {M = M} f a = cast (cong (λ t → App t x) (dropRaised x M)) (apply′ f a)

run : Term → Term → Term → Term → Term
run E M z h = App (App (App E M) z) h

module In {Γ : Context} (g : Valid Γ) where
  Preserves : Term → Term → Set
  Preserves t u = ∀ {C} → Γ ⊢ t ∶ C → Γ ⊢ u ∶ C

  private
    first : ∀ {f x A B C} → Γ ⊢ f ∶ Pi A B → Γ ⊢ App f x ∶ C → Γ ⊢ x ∶ A
    first f p with productParts (Formed.formation (typeFormed g f))
    ... | both (atLevel _ a) _ = argumentAt a f p

    atType : ∀ {v w T} → Γ ⊢ v ∶ T → Γ ⊢ w ∶ T → Preserves v w
    atType l r p = convert r (Formed.formation (typeFormed g p)) (unique l p)

  headStep : ∀ {f f′ x} → Preserves f f′ → Preserves (App f x) (App f′ x)
  headStep h (apply′ f x) = apply′ (h f) x
  headStep h (convert p a q) = convert (headStep h p) a q

  argStep : ∀ {f x y A} B → Γ ⊢ f ∶ A ⇒ B → Preserves x y → Preserves (App f x) (App f y)
  argStep B f h p = atType (call B f (first f p)) (call B f (h (first f p))) p

  module Fold {E N Z S} (elim : Γ ⊢ E ∶ signature N Z S) (succ : Γ ⊢ S ∶ N ⇒ N) where
    module Arguments (M z h x : Term) {C} (p : Γ ⊢ App (run E M z h) x ∶ C) where
      methods = Applied.operator (callParts p)
      base = Applied.operator (callParts methods)
      motive = Applied.operator (callParts base)
      family : Γ ⊢ App E M ∶ cases N Z S M
      family = cast (applyMotive N Z S M) (apply′ elim (first elim motive))
      initial : Γ ⊢ z ∶ App M Z
      initial = first family base
      step = call (method N S M ⇒ result N M) family initial
      branch : Γ ⊢ h ∶ method N S M
      branch = first step methods
      fold = call (result N M) step branch
      input : Γ ⊢ x ∶ N
      input = first fold p
      output : Γ ⊢ App (run E M z h) x ∶ App M x
      output = at fold input

    zeroStep : ∀ M z h → Preserves (App (run E M z h) Z) z
    zeroStep M z h p = atType A.output A.initial p
      where module A = Arguments M z h Z p

    nextStep : ∀ M z h n → Preserves (App (run E M z h) (App S n))
      (App (App h n) (App (run E M z h) n))
    nextStep M z h n p = atType A.output (call (App M (App S n)) branch (at A.fold pred)) p
      where
        module A = Arguments M z h (App S n) p
        pred = first succ A.input
        branch = cast (applyIndex S M n) (apply′ A.branch pred)

  module Sign {abs I N S} (a : Γ ⊢ abs ∶ I ⇒ N) (s : Γ ⊢ S ∶ N ⇒ N) where
    pos : ∀ {plus} → Γ ⊢ plus ∶ N ⇒ I → ∀ x → Preserves (App abs (App plus x)) x
    pos t x p = atType (call N a (first a p)) (first t (first a p)) p
    neg : ∀ {minus} → Γ ⊢ minus ∶ N ⇒ I → ∀ x → Preserves (App abs (App minus x)) (App S x)
    neg t x p = atType (call N a (first a p)) (call N s (first t (first a p))) p

-- A step in the body leaves the binder, its type and the result annotation intact.
module Under {Γ : Context} (g : Valid Γ) where
  lambdaBody : ∀ {A B t u} → (∀ d → In.Preserves {param Γ A} d t u) →
               In.Preserves g (Lam A B t) (Lam A B u)
  lambdaBody h (lambda a b p) = lambda a b (h (param✓ g a) p)
  lambdaBody h (convert p a q) = convert (lambdaBody h p) a q

  letBody : ∀ {A v t u} → (∀ d → In.Preserves {local Γ A v} d t u) →
            In.Preserves g (Let A v t) (Let A v u)
  letBody h (let′ a x p) = let′ a x (h (local✓ g a x) p)
  letBody h (convert p a q) = convert (letBody h p) a q

import ArithmeticConversion as A
import ArithmeticPreservation as Pr
import FunctionTerms as F
import FunctionTyping as FT
import FunctionEmbedding as Emb
import ArithmeticSteps as R
import RationalCheck as Q
open import ArithmeticScope using (Prefix; placed)
open import PreludeExports using (earlier; shift)

old : ∀ {f T} → R.Γ FT.⊢ f ∶ T → A.Δ ⊢ A.here f ∶ A.here T
old p = Emb.typed {Γ = A.At.Δ} (A.At.lift p)

recursor : A.Δ ⊢ A.here (F.var 5) ∶ signature (A.here Q.N) (A.here R.Z) (A.here R.S)
recursor = old (FT.variable′ (FT.skipP (FT.skipP (FT.skipP (FT.skipP (FT.skipP FT.hereP))))))

-- Pin the operator and constructor heads to the declarations through Make.
module Installed (k : Nat) (Γ : Context) (prefix : Prefix k Γ) (g : Valid Γ) where
  private
    m = earlier k Γ prefix
    σ = shift k
    nat = placed k Q.N
    int = placed k Q.I
    zeroN = placed k R.Z
    succ = placed k R.S
    elim = placed k (F.var 5)

    elimOK : Γ ⊢ elim ∶ signature nat zeroN succ
    elimOK = cast (mapSignature σ (A.here Q.N) (A.here R.Z) (A.here R.S)) (substitute m recursor)

    earlierArrow : ∀ {f A B} → A.Δ ⊢ f ∶ A ⇒ B → Γ ⊢ sub σ f ∶ sub σ A ⇒ sub σ B
    earlierArrow {A = X} {B} p = cast (arrow σ X B) (substitute m p)

    s : Γ ⊢ succ ∶ nat ⇒ nat
    s = earlierArrow {A = A.here Q.N} {A.here Q.N} (old Pr.successorOK)
    a : Γ ⊢ placed k R.Steps.abs ∶ int ⇒ nat
    a = earlierArrow {A = A.here Q.I} {A.here Q.N} (old Pr.absOK)

  open In g
  open Fold {elim} {nat} {zeroN} {succ} elimOK s public using (zeroStep; nextStep)
  open Sign {placed k R.Steps.abs} {int} {nat} {succ} a s

  positive : ∀ x → Preserves (App (placed k R.Steps.abs) (App (placed k Pr.plus) x)) x
  positive = pos (earlierArrow {A = A.here Q.N} {A.here Q.I} (old Pr.plusOK))

  negative : ∀ x → Preserves (App (placed k R.Steps.abs) (App (placed k Pr.minus) x)) (App succ x)
  negative = neg (earlierArrow {A = A.here Q.N} {A.here Q.I} (old Pr.minusOK))
