{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module TargetNormalization where

open import Agda.Primitive using (Setω)
open import Agda.Builtin.Bool using (true)
open import RawTerms true
open import FunctionTyping using (Context; Lookup; param; hereP; skipP)
import FunctionTyping as Source
open import FunctionNormalization using (Terminates; FiniteTermination; module DecideTypes)
open import TranslatedTyping using (Valid; nil✓; param✓; _⊩_∶_; variable′; universe′; product; lambda;
  apply′; convert; sourceNormalization; finiteNormalization)
import TranslatedTyping as Target
open import TargetEmbedding using (embed; shift; instantiate; simulate; convertible)
open import RawDefinitions true using (substAll)
open import RecordAccessibility using (beforeSub; under; passive; sort; noneLeft)
open import RecordCandidates using (variableAt)
open import ComputableTypes using (module Interpreted)
open import ComputableFunctions using (Has; typeOfSort; retag; apply; module Product; normal; atSort; given)
open import ComputableEnvironment using (drop; openSub)
open Interpreted

Fits : Context → Sub → Setω
Fits Γ σ = ∀ {i A} → Lookup Γ i A → Has (σ i) (sub σ (embed A))

extend : ∀ {Γ σ A x} → Fits Γ σ → Has x (sub σ (embed A)) → Fits (param Γ A) (consSub x σ)
extend {σ = σ} {A} {x} m h hereP rewrite shift A | drop x σ (embed A) = h
extend {σ = σ} {x = x} m h (skipP {B = B} p) rewrite shift B | drop x σ (embed B) = m p

-- The target requires the body to have type B. Only the fixed inert
-- slot in the encoded lambda differs from the annotated calculus.
mutual
  fundamental : ∀ {Γ σ t A} → Fits Γ σ → Γ ⊩ t ∶ A → Has (sub σ (embed t)) (sub σ (embed A))
  fundamental m (variable′ p) = m p
  fundamental m (universe′ i) = typeOfSort (suc i)
  fundamental m (product {i = i} {j} a b) =
    Product.product (suc i) (suc j) _ _ (fundamental m a) (body m b)
  fundamental m (lambda {i = i} {j} a b t) =
    Product.abstractAt (suc i) (suc j) _ _ (fundamental m a) (body m b)
      (passive sort noneLeft) _ (body m t)
  fundamental {σ = σ} m (apply′ {a = a} {B = B} f x)
    rewrite instantiate B a | subSingle σ (embed B) (embed a) = apply (fundamental m f) (fundamental m x)
  fundamental {σ = σ} m (convert p _ eq) = retag (substAll σ (convertible eq)) (fundamental m p)

  body : ∀ {Γ σ A t B} → Fits Γ σ → param Γ A ⊩ t ∶ B →
         ∀ x → Has x (sub σ (embed A)) →
         Has (sub (liftS inner σ) (embed t) [ x ]) (sub (liftS inner σ) (embed B) [ x ])
  body {σ = σ} {t = t} {B} m p x h
    rewrite sym (openSub σ x (embed t)) | sym (openSub σ x (embed B)) = fundamental (extend m h) p

record Instance (Γ : Context) : Setω where
  constructor witness
  pattern
  field
    images : Sub
    fits : Fits Γ images

-- The images need only witness membership. The proof pulls accessibility
-- back along substitution, so distinct variables need no distinct images.
instanceFor : ∀ {Γ} → Valid Γ → Instance Γ
instanceFor nil✓ = witness var (λ ())
instanceFor (param✓ g a) with instanceFor g
... | witness σ m = witness (consSub (var 0) σ) (extend m (given (evidence d) (variableAt (predicate d) 0)))
  where d = atSort (fundamental m a)

target : Target.TargetNormalization
target {t = t} g p with instanceFor g
... | witness σ m = under embed simulate {t} (beforeSub σ {embed t} (normal (fundamental m p)))

source : ∀ {Γ t T} → Source.Valid Γ → Γ Source.⊢ t ∶ T → Terminates (Source.env Γ) t
source = sourceNormalization target

finite : FiniteTermination
finite = finiteNormalization target

open DecideTypes finite public using (infer; replay)

module Test where
  import FunctionTerms as F
  open import FunctionConversion using (U; meet; stop; _then_)
  open import FunctionTarget using (beta; Backwards; Beta)
  open import FiniteTranslation using (Bare)
  open import FunctionNormalization using (outcome; accepted; rejected; module AliasAllowance)
  open import WellFounded using (Acc)
  open AliasAllowance using (aliasChain)
  open Target using (Sort)

  -- A conversion uses a type-level redex as the result type of a lambda.
  computed = F.App (Bare (Sort 1) (F.var 0)) (Sort 0)
  id = Bare (Sort 0) (F.var 0)
  typed : Source.nil ⊩ id ∶ F.Pi (Sort 0) computed
  typed = lambda (universe′ 0) result (convert (variable′ hereP) result (meet _ stop (beta then stop)))
    where
      result : param Source.nil (Sort 0) ⊩ computed ∶ Sort 1
      result = apply′ {B = Sort 1}
        (lambda (universe′ 1) (universe′ 1) (variable′ hereP)) (universe′ 0)

  terminates : Acc (Backwards Beta) id
  terminates = target nil✓ typed

  acceptsAlias : outcome (replay Source.nil (aliasChain 4) (U 0)) ≡ accepted
  acceptsAlias = refl
  rejectsAlias : outcome (replay Source.nil (aliasChain 4) (U 1)) ≡ rejected
  rejectsAlias = refl
