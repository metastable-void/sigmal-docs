{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module FunctionChecking where

open import FunctionTerms
open import FunctionConversion using (U; Both; both; Empty; equal)
open import LocalDefinitions
open import FunctionTyping
open Formed
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

data Judgment (E P : Set) : Set where
  yes : P → Judgment E P
  no : (P → Empty) → Judgment E P
  incomplete : E → Judgment E P

Decide : Set → Set
Decide = Judgment Empty

Typed : Context → Term → Set
Typed Γ t = Σ Term (λ A → Γ ⊢ t ∶ A)

Position : Context → Nat → Set
Position Γ i = Σ Term (Lookup Γ i)

lookup : (Γ : Context) (i : Nat) → Decide (Position Γ i)
lookup nil i = no (λ { (_ , ()) })
lookup (param Γ A) zero = yes (_ , hereP)
lookup (local Γ A v) zero = yes (_ , hereD)
lookup (param Γ A) (suc i) with lookup Γ i
... | yes (_ , p) = yes (_ , skipP p)
... | no unavailable = no (λ { (_ , skipP p) → unavailable (_ , p) })
lookup (local Γ A v) (suc i) with lookup Γ i
... | yes (_ , p) = yes (_ , skipD p)
... | no unavailable = no (λ { (_ , skipD p) → unavailable (_ , p) })

lookupOf : ∀ {Γ i T} → Γ ⊢ var i ∶ T → Position Γ i
lookupOf (variable′ x) = _ , x
lookupOf (convert p _ _) = lookupOf p

-- Rigid declarations have already been bound as outer assumptions.
unresolved : ∀ {Γ c T} → Γ ⊢ node (constant c) end ∶ T → Empty
unresolved (convert p _ _) = unresolved p

SortHead : Context → Term → Set
SortHead Γ T = Σ Nat (λ i → In (env Γ) T (U i))

record ProductHead (Γ : Context) (T : Term) : Set where
  pattern
  constructor head
  field
    dom cod : Term
    wellFormed : Formed Γ (Pi dom cod)
    exposes : In (env Γ) T (Pi dom cod)

-- These queries receive evidence that their input types have already checked.
record Conversion (E : Set) : Set where
  field
    compare : ∀ {Γ A B} → Valid Γ → Formed Γ A → Formed Γ B → Judgment E (In (env Γ) A B)
    asSort : ∀ {Γ T} → Valid Γ → Formed Γ T → Judgment E (SortHead Γ T)
    asProduct : ∀ {Γ T} → Valid Γ → Formed Γ T → Judgment E (ProductHead Γ T)

record Applied (Γ : Context) (f a : Term) : Set where
  pattern
  constructor call
  field
    dom cod : Term
    operator : Γ ⊢ f ∶ Pi dom cod
    operand′ : Γ ⊢ a ∶ dom

callParts : ∀ {Γ f a T} → Γ ⊢ App f a ∶ T → Applied Γ f a
callParts (apply′ f x) = call _ _ f x
callParts (convert p _ _) = callParts p

-- Recover the argument at the domain of any checked type of the operator.
argumentAt : ∀ {Γ f x A B R i} → Γ ⊢ A ∶ U i → Γ ⊢ f ∶ Pi A B →
             Γ ⊢ App f x ∶ R → Γ ⊢ x ∶ A
argumentAt a f p with callParts p
... | call _ _ op x with localPiInjective (unique op f)
...   | both eq _ = convert x a eq

record LetParts (Γ : Context) (A v t : Term) : Set where
  pattern
  constructor definition
  field
    annotation : Formed Γ A
    value : Γ ⊢ v ∶ A
    bodyType : Typed (local Γ A v) t

letParts : ∀ {Γ A v t T} → Γ ⊢ Let A v t ∶ T → LetParts Γ A v t
letParts (let′ a x t) = definition (atLevel _ a) x (_ , t)
letParts (convert p _ _) = letParts p

-- The replay evidence depends only on the interface and its dependency context.
module ReplayEvidence where
  record Interface (Γ : Context) (T t : Term) : Set where
    pattern
    constructor checked
    field
      contextOK : Valid Γ
      resultType : Formed Γ T
      resultTerm : Γ ⊢ t ∶ T

-- All conversion questions concern types that have already checked.
module Requests where
  data Question : Set where
    compareTypes : ∀ {Γ A B} → Valid Γ → Formed Γ A → Formed Γ B → Question
    exposeSort exposeProduct : ∀ {Γ T} → Valid Γ → Formed Γ T → Question

  Claim : Question → Set
  Claim (compareTypes {Γ} {A} {B} _ _ _) = In (env Γ) A B
  Claim (exposeSort {Γ} {T} _ _) = SortHead Γ T
  Claim (exposeProduct {Γ} {T} _ _) = ProductHead Γ T

  query : ∀ {E} → Conversion E → (q : Question) → Judgment E (Claim q)
  query c (compareTypes g a b) = Conversion.compare c g a b
  query c (exposeSort g p) = Conversion.asSort c g p
  query c (exposeProduct g p) = Conversion.asProduct c g p

  data Plan (P : Set) : Set where
    prove : P → Plan P
    refute : (P → Empty) → Plan P
    ask : (q : Question) → (Claim q → Plan P) → (P → Claim q) → Plan P

  -- A later judgment Q must imply the prerequisite P. That gives the
  -- caller its counterproof if the prerequisite fails.
  require : ∀ {P Q} → Plan P → (Q → P) → (P → Plan Q) → Plan Q
  require (prove p) needed next = next p
  require (refute absent) needed next = refute (λ q → absent (needed q))
  require (ask q then necessary) needed next =
    ask q (λ p → require (then p) needed next) (λ result → necessary (needed result))

  run : ∀ {E P} → Conversion E → Plan P → Judgment E P
  run c (prove p) = yes p
  run c (refute absent) = no absent
  run c (ask q then necessary) with query c q
  ... | yes p = run c (then p)
  ... | no absent = no (λ result → absent (necessary result))
  ... | incomplete e = incomplete e

module Rules where
  open Requests
  open ReplayEvidence

  checking : ∀ {Γ t A} → Valid Γ → Formed Γ A → Plan (Typed Γ t) → Plan (Γ ⊢ t ∶ A)
  checking g a typed = require typed (λ p → _ , p) λ { (_ , p) →
    ask (compareTypes g (typeFormed g p) a)
        (λ eq → prove (convert p (formation a) eq)) (unique p) }

  formationOf : ∀ {Γ t} → Valid Γ → Plan (Typed Γ t) → Plan (Formed Γ t)
  formationOf g typed = require typed (λ a → _ , formation a) λ { (_ , p) →
    ask (exposeSort g (typeFormed g p))
        (λ { (i , eq) → prove (atLevel i (convert p (universe′ i) eq)) })
        (λ a → _ , unique p (formation a)) }

  FunctionAt : Context → Term → Set
  FunctionAt Γ f = Σ Term (λ A → Σ Term (λ B → Γ ⊢ f ∶ Pi A B))

  functionOf : ∀ {Γ f} → Valid Γ → Plan (Typed Γ f) → Plan (FunctionAt Γ f)
  functionOf g typed = require typed (λ { (_ , _ , p) → _ , p }) λ { (_ , p) →
    ask (exposeProduct g (typeFormed g p))
        (λ { (head A B formed eq) → prove (A , B , convert p (formation formed) eq) })
        (λ { (A , B , q) → head A B (typeFormed g q) (unique p q) }) }

  checkArgument : ∀ {Γ f a A B} → Valid Γ → Γ ⊢ f ∶ Pi A B → Plan (Typed Γ a) →
                  Plan (Typed Γ (App f a))
  checkArgument {Γ} {f} {a} {A} g opProof possible with productParts (formation (typeFormed g opProof))
  ... | both dom _ = require (checking g dom possible) needed (λ x → prove (_ , apply′ opProof x))
    where
      needed : Typed Γ (App f a) → Γ ⊢ a ∶ A
      needed (_ , p) = argumentAt (formation dom) opProof p

  left : ∀ {A B : Set} → Both A B → A
  left (both a b) = a

  right : ∀ {A B : Set} → Both A B → B
  right (both a b) = b

  infer : ∀ {Γ} → Valid Γ → (t : Term) → Plan (Typed Γ t)
  infer {Γ} g (var i) with lookup Γ i
  ... | yes (_ , p) = prove (_ , variable′ p)
  ... | no absent = refute (λ { (_ , p) → absent (lookupOf p) })
  infer g (node (constant c) end) = refute (λ { (_ , p) → unresolved p })
  infer g (U i) = prove (_ , universe′ i)
  infer g (Pi A B) =
    require (formationOf g (infer g A)) (λ { (_ , p) → left (productParts p) }) λ { (atLevel _ a) →
    let inner = param✓ g a in
    require (formationOf inner (infer inner B)) (λ { (_ , p) → right (productParts p) }) λ { (atLevel _ b) →
    prove (_ , product a b) } }
  infer g (Lam A B t) =
    require (formationOf g (infer g A)) (λ { (_ , p) → LambdaParts.domain (lambdaParts p) }) λ { (atLevel _ a) →
    let inner = param✓ g a in
    require (formationOf inner (infer inner B)) (λ { (_ , p) → LambdaParts.result (lambdaParts p) }) λ cod →
    require (checking inner cod (infer inner t)) (λ { (_ , p) → LambdaParts.term (lambdaParts p) }) λ body →
    prove (_ , lambda a (formation cod) body) }
  infer g (App f a) =
    require (functionOf g (infer g f)) (λ { (_ , p) → _ , _ , Applied.operator (callParts p) })
      (λ { (_ , _ , opProof) → checkArgument g opProof (infer g a) })
  infer g (Let A v t) =
    require (formationOf g (infer g A)) (λ { (_ , p) → LetParts.annotation (letParts p) }) λ dom →
    require (checking g dom (infer g v)) (λ { (_ , p) → LetParts.value (letParts p) }) λ x →
    let inner = local✓ g (formation dom) x in
    require (infer inner t) (λ { (_ , p) → LetParts.bodyType (letParts p) }) λ { (_ , body) →
    prove (_ , let′ (formation dom) x body) }

  validateContext : (Γ : Context) → Plan (Valid Γ)
  validateContext nil = prove nil✓
  validateContext (param Γ A) =
    require (validateContext Γ) (λ { (param✓ g _) → g }) λ g →
    require (formationOf g (infer g A)) (λ { (param✓ _ a) → atLevel _ a }) λ { (atLevel _ a) →
    prove (param✓ g a) }
  validateContext (local Γ A v) =
    require (validateContext Γ) (λ { (local✓ g _ _) → g }) λ g →
    require (formationOf g (infer g A)) (λ { (local✓ _ a _) → atLevel _ a }) λ dom →
    require (checking g dom (infer g v)) (λ { (local✓ _ _ x) → x }) λ x →
    prove (local✓ g (formation dom) x)

  replayIn : ∀ {Γ} → Valid Γ → (T t : Term) → Plan (Interface Γ T t)
  replayIn g T t =
    require (formationOf g (infer g T)) Interface.resultType λ a →
    require (checking g a (infer g t)) Interface.resultTerm λ p →
    prove (checked g a p)

  replay : (Γ : Context) (T t : Term) → Plan (Interface Γ T t)
  replay Γ T t = require (validateContext Γ) Interface.contextOK (λ g → replayIn g T t)

module Check {E : Set} (conversion : Conversion E) where
  open ReplayEvidence public
  open Rules public using (FunctionAt)

  private
    continue : ∀ {P Q} → Judgment E P → (Q → P) →
               (Requests.Plan P → Requests.Plan Q) → Judgment E Q
    continue (yes p) needed step = Requests.run conversion (step (Requests.prove p))
    continue (no absent) needed step = no (λ q → absent (needed q))
    continue (incomplete e) needed step = incomplete e

  checking : ∀ {Γ t A} → Valid Γ → Formed Γ A → Judgment E (Typed Γ t) → Judgment E (Γ ⊢ t ∶ A)
  checking g a typed = continue typed (λ p → _ , p) (Rules.checking g a)

  formationOf : ∀ {Γ t} → Valid Γ → Judgment E (Typed Γ t) → Judgment E (Formed Γ t)
  formationOf g typed = continue typed (λ a → _ , formation a) (Rules.formationOf g)

  functionOf : ∀ {Γ f} → Valid Γ → Judgment E (Typed Γ f) → Judgment E (FunctionAt Γ f)
  functionOf g typed = continue typed (λ { (_ , _ , p) → _ , p }) (Rules.functionOf g)

  checkArgument : ∀ {Γ f a A B} → Valid Γ → Γ ⊢ f ∶ Pi A B → Judgment E (Typed Γ a) →
                  Judgment E (Typed Γ (App f a))
  checkArgument g opProof possible =
    continue possible (λ { (_ , p) → _ , Applied.operand′ (callParts p) }) (Rules.checkArgument g opProof)

  infer : ∀ {Γ} → Valid Γ → (t : Term) → Judgment E (Typed Γ t)
  infer g t = Requests.run conversion (Rules.infer g t)

  validateContext : (Γ : Context) → Judgment E (Valid Γ)
  validateContext Γ = Requests.run conversion (Rules.validateContext Γ)

  replay : (Γ : Context) (T t : Term) → Judgment E (Interface Γ T t)
  replay Γ T t = Requests.run conversion (Rules.replay Γ T t)
