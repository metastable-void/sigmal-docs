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

module Check {E : Set} (conversion : Conversion E) where
  open ReplayEvidence public
  open Conversion conversion

  checking : ∀ {Γ t A} → Valid Γ → Formed Γ A → Judgment E (Typed Γ t) → Judgment E (Γ ⊢ t ∶ A)
  checking g a (incomplete e) = incomplete e
  checking g a (no missing) = no (λ p → missing (_ , p))
  checking g a (yes (_ , p)) with compare g (typeFormed g p) a
  ... | incomplete e = incomplete e
  ... | yes eq = yes (convert p (formation a) eq)
  ... | no distinct = no (λ q → distinct (unique p q))

  formationOf : ∀ {Γ t} → Valid Γ → Judgment E (Typed Γ t) → Judgment E (Formed Γ t)
  formationOf g (incomplete e) = incomplete e
  formationOf g (no missing) = no (λ a → missing (_ , formation a))
  formationOf g (yes (_ , p)) with asSort g (typeFormed g p)
  ... | incomplete e = incomplete e
  ... | yes (i , eq) = yes (atLevel i (convert p (universe′ i) eq))
  ... | no absent = no (λ a → absent (_ , unique p (formation a)))

  FunctionAt : Context → Term → Set
  FunctionAt Γ f = Σ Term (λ A → Σ Term (λ B → Γ ⊢ f ∶ Pi A B))

  functionOf : ∀ {Γ f} → Valid Γ → Judgment E (Typed Γ f) → Judgment E (FunctionAt Γ f)
  functionOf g (incomplete e) = incomplete e
  functionOf g (no missing) = no (λ { (_ , _ , p) → missing (_ , p) })
  functionOf g (yes (T , p)) with asProduct g (typeFormed g p)
  ... | incomplete e = incomplete e
  ... | yes (head A B formed eq) = yes (A , B , convert p (formation formed) eq)
  ... | no absent = no (λ { (A , B , q) → absent (head A B (typeFormed g q) (unique p q)) })

  checkArgument : ∀ {Γ f a A B} → Valid Γ → Γ ⊢ f ∶ Pi A B → Judgment E (Typed Γ a) →
                  Judgment E (Typed Γ (App f a))
  checkArgument {Γ} {f = fun} {a} {A} g f possible with productParts (formation (typeFormed g f))
  ... | both dom cod with checking g dom possible
  ...   | incomplete e = incomplete e
  ...   | yes x = yes (_ , apply′ f x)
  ...   | no wrong = no (λ { (_ , p) → contradict (callParts p) })
    where
      contradict : Applied Γ fun a → Empty
      contradict (call _ _ h x) with localPiInjective (unique h f)
      ... | both eq _ = wrong (convert x (formation dom) eq)

  infer : ∀ {Γ} → Valid Γ → (t : Term) → Judgment E (Typed Γ t)
  infer {Γ} g (var i) with lookup Γ i
  ... | yes (_ , p) = yes (_ , variable′ p)
  ... | no absent = no (λ { (_ , p) → absent (lookupOf p) })
  infer g (node (constant c) end) = no (λ { (_ , p) → unresolved p })
  infer g (U i) = yes (_ , universe′ i)
  infer g (Pi A B) with formationOf g (infer g A)
  ... | incomplete e = incomplete e
  ... | no invalid = no (λ { (_ , p) → invalid (domainOf p) })
    where
      domainOf : ∀ {Γ A B T} → Γ ⊢ Pi A B ∶ T → Formed Γ A
      domainOf p with productParts p
      ... | both dom _ = dom
  ... | yes (atLevel i a) with formationOf (param✓ g a) (infer (param✓ g a) B)
  ...   | incomplete e = incomplete e
  ...   | no invalid = no (λ { (_ , p) → invalid (resultOf p) })
    where
      resultOf : ∀ {Γ A B T} → Γ ⊢ Pi A B ∶ T → Formed (param Γ A) B
      resultOf p with productParts p
      ... | both _ cod = cod
  ...   | yes (atLevel j b) = yes (_ , product a b)
  infer g (Lam A B t) with formationOf g (infer g A)
  ... | incomplete e = incomplete e
  ... | no invalid = no (λ { (_ , p) → invalid (LambdaParts.domain (lambdaParts p)) })
  ... | yes (atLevel i a) with formationOf (param✓ g a) (infer (param✓ g a) B)
  ...   | incomplete e = incomplete e
  ...   | no invalid = no (λ { (_ , p) → invalid (LambdaParts.result (lambdaParts p)) })
  ...   | yes cod with checking (param✓ g a) cod (infer (param✓ g a) t)
  ...     | incomplete e = incomplete e
  ...     | no wrong = no (λ { (_ , p) → wrong (LambdaParts.term (lambdaParts p)) })
  ...     | yes body = yes (_ , lambda a (formation cod) body)
  infer g (App f a) with functionOf g (infer g f)
  ... | incomplete e = incomplete e
  ... | no missing = no (λ { (_ , p) → missing (_ , _ , Applied.operator (callParts p)) })
  ... | yes (A , B , h) = checkArgument g h (infer g a)
  infer g (Let A v t) with formationOf g (infer g A)
  ... | incomplete e = incomplete e
  ... | no invalid = no (λ { (_ , p) → invalid (LetParts.annotation (letParts p)) })
  ... | yes dom with checking g dom (infer g v)
  ...   | incomplete e = incomplete e
  ...   | no wrong = no (λ { (_ , p) → wrong (LetParts.value (letParts p)) })
  ...   | yes x with infer (local✓ g (formation dom) x) t
  ...     | incomplete e = incomplete e
  ...     | no missing = no (λ { (_ , p) → missing (LetParts.bodyType (letParts p)) })
  ...     | yes (_ , body) = yes (_ , let′ (formation dom) x body)

  validateContext : (Γ : Context) → Judgment E (Valid Γ)
  validateContext nil = yes nil✓
  validateContext (param Γ A) with validateContext Γ
  ... | incomplete e = incomplete e
  ... | no invalid = no (λ { (param✓ g _) → invalid g })
  ... | yes g with formationOf g (infer g A)
  ...   | incomplete e = incomplete e
  ...   | no invalid = no (λ { (param✓ _ a) → invalid (atLevel _ a) })
  ...   | yes (atLevel _ a) = yes (param✓ g a)
  validateContext (local Γ A v) with validateContext Γ
  ... | incomplete e = incomplete e
  ... | no invalid = no (λ { (local✓ g _ _) → invalid g })
  ... | yes g with formationOf g (infer g A)
  ...   | incomplete e = incomplete e
  ...   | no invalid = no (λ { (local✓ _ a _) → invalid (atLevel _ a) })
  ...   | yes dom with checking g dom (infer g v)
  ...     | incomplete e = incomplete e
  ...     | no wrong = no (λ { (local✓ _ _ x) → wrong x })
  ...     | yes x = yes (local✓ g (formation dom) x)

  replay : (Γ : Context) (T t : Term) → Judgment E (Interface Γ T t)
  replay Γ T t with validateContext Γ
  ... | incomplete e = incomplete e
  ... | no invalid = no (λ { (checked g _ _) → invalid g })
  ... | yes g with formationOf g (infer g T)
  ...   | incomplete e = incomplete e
  ...   | no invalid = no (λ { (checked _ a _) → invalid a })
  ...   | yes a with checking g a (infer g t)
  ...     | incomplete e = incomplete e
  ...     | no wrong = no (λ { (checked _ _ p) → wrong p })
  ...     | yes p = yes (checked g a p)
