{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ArithmeticRoots where

open import Agda.Builtin.Bool using (true)
open import RawTerms true
open import RawConversion true using (U; both)
open import RawTyping true using (Context; param; local; Valid; _⊢_∶_;
  apply′; typeFormed; module Formed; productParts; atLevel; unique; convert; substitute)
open import RawDefinitions true using (dropRaised; expandShift)
open import RawChecking true using (argumentAt)
open import Agda.Builtin.Sigma using (Σ; _,_; snd)
open import Agda.Builtin.Unit using (⊤; tt)
import RawDefinitions true as D
import RawTyping true as T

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

run : Term → Term → Term → Term → Term
run E M z h = App (App (App E M) z) h

-- Both judgments use the same inversion argument. Only the operator
-- and the partial applications need uniqueness of their assigned types.
module Calls (Rel : D.Env → Term → Term → Set) (Γ : Context)
    (Head : Term → Set) (more : ∀ {f x} → Head f → Head (App f x))
    (first : ∀ {f x A B C} → Head f → T.Judgments._⊢_∶_ Rel Γ f (Pi A B) →
             T.Judgments._⊢_∶_ Rel Γ (App f x) C → T.Judgments._⊢_∶_ Rel Γ x A)
    (atType : ∀ {v w T C} → Head v → T.Judgments._⊢_∶_ Rel Γ v T → T.Judgments._⊢_∶_ Rel Γ w T →
              T.Judgments._⊢_∶_ Rel Γ v C → T.Judgments._⊢_∶_ Rel Γ w C) where
  module J = T.Judgments Rel
  recast : ∀ {Γ t A B} → A ≡ B → Γ J.⊢ t ∶ A → Γ J.⊢ t ∶ B
  recast refl p = p

  call : ∀ {Γ f x A} B → Γ J.⊢ f ∶ A ⇒ B → Γ J.⊢ x ∶ A → Γ J.⊢ App f x ∶ B
  call {x = x} B f a = recast (dropRaised x B) (J.apply′ f a)

  at : ∀ {Γ f x N M} → Γ J.⊢ f ∶ result N M → Γ J.⊢ x ∶ N → Γ J.⊢ App f x ∶ App M x
  at {x = x} {M = M} f a = recast (cong (λ t → App t x) (dropRaised x M)) (J.apply′ f a)

  operator : ∀ {f x A} → Γ J.⊢ App f x ∶ A → Σ Term λ T → Γ J.⊢ f ∶ T
  operator (J.apply′ f _) = _ , f
  operator (J.convert t _ _) = operator t

  Preserves : Term → Term → Set
  Preserves t u = ∀ {C} → Γ J.⊢ t ∶ C → Γ J.⊢ u ∶ C

  headStep : ∀ {f f′ x} → Preserves f f′ → Preserves (App f x) (App f′ x)
  headStep h (J.apply′ f x) = J.apply′ (h f) x
  headStep h (J.convert p a q) = J.convert (headStep h p) a q

  module Fold {E N Z S} (e : Head E) (s : Head S) (elim : Γ J.⊢ E ∶ signature N Z S) (succ : Γ J.⊢ S ∶ N ⇒ N) where
    module Arguments (M z h x : Term) {C} (p : Γ J.⊢ App (run E M z h) x ∶ C) where
      methods = snd (operator p)
      base = snd (operator methods)
      motive = snd (operator base)
      family : Γ J.⊢ App E M ∶ cases N Z S M
      family = recast (applyMotive N Z S M) (J.apply′ elim (first e elim motive))
      initial : Γ J.⊢ z ∶ App M Z
      initial = first (more e) family base
      step = call (method N S M ⇒ result N M) family initial
      branch : Γ J.⊢ h ∶ method N S M
      branch = first (more (more e)) step methods
      fold = call (result N M) step branch
      input : Γ J.⊢ x ∶ N
      input = first (more (more (more e))) fold p
      output : Γ J.⊢ App (run E M z h) x ∶ App M x
      output = at fold input

    zeroStep : ∀ M z h → Preserves (App (run E M z h) Z) z
    zeroStep M z h p = atType (more (more (more (more e)))) A.output A.initial p
      where module A = Arguments M z h Z p

    nextStep : ∀ M z h n → Preserves (App (run E M z h) (App S n))
      (App (App h n) (App (run E M z h) n))
    nextStep M z h n p = atType (more (more (more (more e)))) A.output (call (App M (App S n)) branch (at A.fold pred)) p
      where
        module A = Arguments M z h (App S n) p
        pred = first s succ A.input
        branch = recast (applyIndex S M n) (J.apply′ A.branch pred)

  module Sign {abs I N S} (head : Head abs) (a : Γ J.⊢ abs ∶ I ⇒ N) (s : Γ J.⊢ S ∶ N ⇒ N) where
    pos : ∀ {plus} → Head plus → Γ J.⊢ plus ∶ N ⇒ I → ∀ x → Preserves (App abs (App plus x)) x
    pos tag t x p = atType (more head) (call N a (first head a p)) (first tag t (first head a p)) p
    neg : ∀ {minus} → Head minus → Γ J.⊢ minus ∶ N ⇒ I → ∀ x → Preserves (App abs (App minus x)) (App S x)
    neg tag t x p = atType (more head) (call N a (first head a p)) (call N s (first tag t (first head a p))) p

module In {Γ : Context} (g : Valid Γ) where
  private
    first : ∀ {f x A B C} → ⊤ → Γ ⊢ f ∶ Pi A B → Γ ⊢ App f x ∶ C → Γ ⊢ x ∶ A
    first _ f p with productParts (Formed.formation (typeFormed g f))
    ... | both (atLevel _ a) _ = argumentAt a f p

    atType : ∀ {v w T C} → ⊤ → Γ ⊢ v ∶ T → Γ ⊢ w ∶ T → Γ ⊢ v ∶ C → Γ ⊢ w ∶ C
    atType _ l r p = convert r (Formed.formation (typeFormed g p)) (unique l p)

  module Core = Calls D.In Γ (λ _ → ⊤) (λ _ → tt) first atType
  open Core public using (Preserves; headStep)
  module Fold {E N Z S} = Core.Fold {E} {N} {Z} {S} tt tt
  module Sign {abs I N S} = Core.Sign {abs} {I} {N} {S} tt

  argStep : ∀ {f x y A} B → Γ ⊢ f ∶ A ⇒ B → Preserves x y → Preserves (App f x) (App f y)
  argStep B f h p = atType tt (Core.call B f (first tt f p)) (Core.call B f (h (first tt f p))) p

-- A step in the body leaves the binder, its type and the result annotation intact.
module Under (Rel : D.Env → Term → Term → Set) {Γ : Context} where
  module J = T.Judgments Rel

  lambdaBody : ∀ {A B t u C} →
    (∀ {i} → Γ J.⊢ A ∶ U i → param Γ A J.⊢ t ∶ B → param Γ A J.⊢ u ∶ B) →
    Γ J.⊢ Lam A B t ∶ C → Γ J.⊢ Lam A B u ∶ C
  lambdaBody h (J.lambda a b p) = J.lambda a b (h a p)
  lambdaBody h (J.convert p a q) = J.convert (lambdaBody h p) a q

  letBody : ∀ {A v t u C} →
    (∀ {i B} → Γ J.⊢ A ∶ U i → local Γ A v J.⊢ t ∶ B → local Γ A v J.⊢ u ∶ B) →
    Γ J.⊢ Let A v t ∶ C → Γ J.⊢ Let A v u ∶ C
  letBody h (J.let′ a x p) = J.let′ a x (h a p)
  letBody h (J.convert p a q) = J.convert (letBody h p) a q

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
module Installed (k : Nat) (Γ : Context) (prefix : Prefix k Γ) where
  module Types where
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

  module Steps (g : Valid Γ) where
    open Types
    open In g
    open Fold {elim} {nat} {zeroN} {succ} elimOK s public using (zeroStep; nextStep)
    open Sign {placed k R.Steps.abs} {int} {nat} {succ} a s

    positive : ∀ x → Preserves (App (placed k R.Steps.abs) (App (placed k Pr.plus) x)) x
    positive = pos tt (earlierArrow {A = A.here Q.N} {A.here Q.I} (old Pr.plusOK))

    negative : ∀ x → Preserves (App (placed k R.Steps.abs) (App (placed k Pr.minus) x)) (App succ x)
    negative = neg tt (earlierArrow {A = A.here Q.N} {A.here Q.I} (old Pr.minusOK))
