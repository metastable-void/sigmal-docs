{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module FunctionBinders where

open import Agda.Builtin.Bool using (Bool; false)

module Syntax (records : Bool) where
  open import RawTerms records
  -- Annotations have already been resolved in the scope of the preceding
  -- binders. A reference to a declaration keeps its identity at each use.
  data Header : Set where
    result : Term → Header
    bind : Term → Header → Header

  signature : Header → Term
  signature (result C) = C
  signature (bind A rest) = Pi A (signature rest)

  abstraction : Header → Term → Term
  abstraction (result C) body = body
  abstraction (bind A rest) body = Lam A (signature rest) (abstraction rest body)

open Syntax false public
open import FunctionTerms
open import FunctionConversion using (U)
open import FunctionTyping using (Context; nil; param; _⊢_∶_; Formed; atLevel; product; lambda)
open import FunctionNormalization using (Outcome; outcome; accepted; rejected; module WithBudget)

bodyContext : Context → Header → Context
bodyContext Γ (result _) = Γ
bodyContext Γ (bind A rest) = bodyContext (param Γ A) rest

bodyType : Header → Term
bodyType (result C) = C
bodyType (bind _ rest) = bodyType rest

data FormedHeader (Γ : Context) : Header → Set where
  ends : ∀ {C} → Formed Γ C → FormedHeader Γ (result C)
  extends : ∀ {A rest} → Formed Γ A → FormedHeader (param Γ A) rest →
            FormedHeader Γ (bind A rest)

signature-formed : ∀ {Γ h} → FormedHeader Γ h → Formed Γ (signature h)
signature-formed (ends c) = c
signature-formed (extends a rest) =
  atLevel _ (product (Formed.formation a) (Formed.formation (signature-formed rest)))

abstraction-typed : ∀ {Γ h body} → FormedHeader Γ h → bodyContext Γ h ⊢ body ∶ bodyType h →
                    Γ ⊢ abstraction h body ∶ signature h
abstraction-typed (ends _) p = p
abstraction-typed (extends a rest) p =
  lambda (Formed.formation a) (Formed.formation (signature-formed rest)) (abstraction-typed rest p)

-- Substitute surrounding dependencies before expansion or after it.
-- Each new parameter protects its own occurrences from the substitution.
subHeader : Sub → Header → Header
subHeader σ (result C) = result (sub σ C)
subHeader σ (bind A rest) = bind (sub σ A) (subHeader (liftS inner σ) rest)

underHeader : Sub → Header → Sub
underHeader σ (result _) = σ
underHeader σ (bind _ rest) = underHeader (liftS inner σ) rest

sub-signature : ∀ σ h → sub σ (signature h) ≡ signature (subHeader σ h)
sub-signature σ (result _) = refl
sub-signature σ (bind _ rest) rewrite sub-signature (liftS inner σ) rest = refl

sub-abstraction : ∀ σ h t → sub σ (abstraction h t) ≡
  abstraction (subHeader σ h) (sub (underHeader σ h) t)
sub-abstraction σ (result _) t = refl
sub-abstraction σ (bind _ rest) t
  rewrite sub-signature (liftS inner σ) rest | sub-abstraction (liftS inner σ) rest t = refl

-- Distinct opaque family references stand for already-resolved nominal
-- families. An opaque repack function stands for projection and rebuilding.
module Annotations where
  family = Pi (U 0) (U 0)
  -- From oldest to newest: Fresh, In, Out.
  families = param (param (param nil family) family) family
  repackType = Pi (U 0) (Pi (App (var 2) (var 0)) (App (var 2) (var 1)))
  Γ = param families repackType

  -- input lives under A. output and the body live under A, x.
  input = App (var 3) (var 0)
  output = App (var 3) (var 1)
  rest = bind input (result output)
  header = bind (U 0) rest
  repackBody = App (App (var 2) (var 1)) (var 0)

  shared : outcome (WithBudget.replay 0 Γ (signature header) (abstraction header repackBody)) ≡ accepted
  shared = refl

  -- Returning x directly would require the input and output families to agree.
  same-shape : outcome (WithBudget.replay 0 Γ (signature header) (abstraction header (var 0))) ≡ rejected
  same-shape = refl

  -- Both bad annotations form products. Checking the outer lambda then
  -- compares its claimed codomain with the actual inner lambda's type.
  wrong : Term → Term
  wrong innerType = Lam (U 0) innerType (abstraction rest repackBody)
  verdict : Term → Outcome
  verdict innerType = outcome (WithBudget.replay 0 Γ (Pi (U 0) innerType) (wrong innerType))

  fresh-input : verdict (Pi (App (var 4) (var 0)) output) ≡ rejected
  fresh-input = refl

  fresh-output : verdict (Pi input (App (var 5) (var 1))) ≡ rejected
  fresh-output = refl

-- Both x and y have type A. Only the most recent one indexes the result.
module DependentResult where
  a = param nil (U 0)
  p = param a (Pi (var 0) (U 0))
  -- make : (z : A) -> P z
  Γ = param p (Pi (var 1) (App (var 1) (var 0)))
  -- In the body the nearest variables are y, x, make, P, A.
  atY = App (var 3) (var 0)
  atX = App (var 3) (var 1)
  header = bind (var 2) (bind (var 3) (result atY))
  body = App (var 2) (var 0)

  nearest : outcome (WithBudget.replay 0 Γ (signature header) (abstraction header body)) ≡ accepted
  nearest = refl

  outerClaim = Pi (var 3) atX
  captured = Lam (var 2) outerClaim (Lam (var 3) atY body)
  wrong-binder : outcome (WithBudget.replay 0 Γ (Pi (var 2) outerClaim) captured) ≡ rejected
  wrong-binder = refl

-- Both source operands of A -> B were elaborated in the same context.
module AnonymousArrow where
  open import FunctionTyping using (maxN; renameTyped; weakenP; apply′)

  arrow : Term → Term → Term
  arrow A B = Pi A (ren suc B)

  formed : ∀ {Γ A B i j} → Γ ⊢ A ∶ U i → Γ ⊢ B ∶ U j →
           Γ ⊢ arrow A B ∶ U (maxN i j)
  formed a b = product a (renameTyped weakenP b)

  result-at : ∀ B a → (ren suc B [ a ]) ≡ B
  result-at B a = subRen (single a) suc var (λ _ → refl) B ∙ subId var (λ _ → refl) B

  applyArrow : ∀ {Γ f x A B} → Γ ⊢ f ∶ arrow A B → Γ ⊢ x ∶ A → Γ ⊢ App f x ∶ B
  applyArrow {x = x} {B = B} f t with apply′ f t
  ... | p rewrite result-at B x = p

  specializes : ∀ σ A B → sub σ (arrow A B) ≡ arrow (sub σ A) (sub σ B)
  specializes σ A B = cong (Pi (sub σ A))
    (subRen (liftS inner σ) suc (λ i → ren suc (σ i)) (λ _ → refl) B ∙
     sym (renSub suc σ (λ i → ren suc (σ i)) (λ _ → refl) B))

  -- In context A : U 0, both candidate products live in U 1.
  withA = param nil (U 0)
  correct = arrow (U 0) (var 0)
  captured = Pi (U 0) (var 0)

  correct-forms : outcome (WithBudget.replay 0 withA (U 1) correct) ≡ accepted
  correct-forms = refl
  captured-forms : outcome (WithBudget.replay 0 withA (U 1) captured) ≡ accepted
  captured-forms = refl

  -- Also assume a : A. Under the anonymous type parameter, a is 1 and A is 2.
  withValue = param withA (var 0)
  returns-a = Lam (U 0) (var 2) (var 1)
  check : Term → Outcome
  check T = outcome (WithBudget.replay 0 withValue (ren suc T) returns-a)

  constant-result : check correct ≡ accepted
  constant-result = refl
  dependent-impostor : check captured ≡ rejected
  dependent-impostor = refl
