{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ProductFormation where

open import Agda.Builtin.Sigma using (Σ; _,_)
open import FunctionChecking using (Decide; yes; no)
open import FunctionTerms using (_≡_; refl; cong; sym; _∙_)
open import NaturalNormalForms using (Context; nat; Var; here; there)
open import NaturalEvaluation using (Term; var; s; z; lam; app; bind; recN)
open import NaturalConversion using (Map; terms; walk; lift; cons; _≈_; same; flip; chain; succC)
import NaturalConversion as C
open import OpenNaturalConversion using (nf; nfEq; subEq; renameEq)
open import JointNaturalLevels using (More; Bound; single; replay; module Products)
import JointNaturalLevels as J
import RecursiveLevels as R
open import RecursiveLevels using (finite)

private variable
  Γ Δ Θ : Context

-- In this experiment each dependent product binds a natural number.
data Ty (Γ : Context) : Set where
  U : Term Γ nat → Ty Γ
  Π : Ty (More Γ) → Ty Γ

sub : Map Term Γ Δ → Ty Γ → Ty Δ
sub σ (U k) = U (walk terms σ k)
sub σ (Π B) = Π (sub (lift terms σ) B)

infix 5 _[_]
_[_] : Ty (More Γ) → Term Γ nat → Ty Γ
B [ a ] = sub (cons a var) B

-- Use the same binder law as substitution on natural expressions.
import ProductClosure as Close
open Close using (module Fusion; finiteSub; normal)

fusion : {σ : Map Term Δ Θ} {τ : Map Term Γ Δ} {υ : Map Term Γ Θ} →
         Fusion.Law σ τ υ → ∀ B → sub σ (sub τ B) ≡ sub υ B
fusion p (U k) = cong U (Fusion.fusion p k)
fusion p (Π B) = cong Π (fusion (Fusion.under p) B)

identity : {σ : Map Term Γ Γ} → (∀ {A} (x : Var Γ A) → σ x ≡ var x) → ∀ B → sub σ B ≡ B
identity p (U k) = cong U (C.identitySub p k)
identity p (Π B) = cong Π (identity (C.idUnder p) B)

instantiate : (σ : Map Term Γ Δ) (B : Ty (More Γ)) (a : Term Γ nat) →
              sub σ (B [ a ]) ≡ (sub (lift terms σ) B [ walk terms σ a ])
instantiate σ B a =
  fusion {υ = cons (walk terms σ a) σ} (λ { here → refl ; (there _) → refl }) B ∙
  sym (fusion (Close.atArgument σ a) B)

-- Conversion checks the types in binder order. A bound by itself is
-- never evidence that the two types convert.
infix 4 _≃_
data _≃_ {Γ : Context} : Ty Γ → Ty Γ → Set where
  index : ∀ {k m} → k ≈ m → U k ≃ U m
  product : ∀ {A B} → A ≃ B → Π A ≃ Π B

self : ∀ (A : Ty Γ) → A ≃ A
self (U k) = index same
self (Π A) = product (self A)

reverse : ∀ {A B : Ty Γ} → A ≃ B → B ≃ A
reverse (index p) = index (flip p)
reverse (product p) = product (reverse p)

trans : ∀ {A B D : Ty Γ} → A ≃ B → B ≃ D → A ≃ D
trans (index p) (index q) = index (chain p q)
trans (product p) (product q) = product (trans p q)

move : (σ : Map Term Γ Δ) → ∀ {A B} → A ≃ B → sub σ A ≃ sub σ B
move σ (index p) = index (subEq σ p)
move σ (product p) = product (move (lift terms σ) p)

-- A call may reduce its argument before instantiating the result type.
private
  Agree : Map Term Γ Δ → Map Term Γ Δ → Set
  Agree σ τ = ∀ {A} (x : Var _ A) → σ x ≈ τ x

  under : ∀ {A} {σ τ : Map Term Γ Δ} → Agree σ τ → Agree (lift {A = A} terms σ) (lift terms τ)
  under h here = same
  under h (there x) = renameEq there (h x)

  pointwise : ∀ {A} {σ τ : Map Term Γ Δ} → Agree σ τ → (t : Term Γ A) →
              walk terms σ t ≈ walk terms τ t
  pointwise h (var x) = h x
  pointwise h z = same
  pointwise h (s k) = succC (pointwise h k)
  pointwise h (lam b) = C.lambdaC (pointwise (under h) b)
  pointwise h (app f a) = C.applyC (pointwise h f) (pointwise h a)
  pointwise h (bind a b) = C.letC (pointwise h a) (pointwise (under h) b)
  pointwise h (recN b f n) = C.recC (pointwise h b) (pointwise h f) (pointwise h n)

  agree : ∀ {σ τ : Map Term Γ Δ} → Agree σ τ → (B : Ty Γ) → sub σ B ≃ sub τ B
  agree h (U k) = index (pointwise h k)
  agree h (Π B) = product (agree (under h) B)

sameArgument : ∀ {a b : Term Γ nat} → a ≈ b → ∀ B → B [ a ] ≃ B [ b ]
sameArgument p = agree (λ { here → p ; (there _) → same })

-- Read the level of the checked body before closing the Nat binder.
data Forms {Γ : Context} : Ty Γ → Bound Γ → Set where
  universe : ∀ k → Forms (U k) (single (finite (nf (s k))))
  over : ∀ {B l b} → Forms B l → Close.Closes l b → Forms (Π B) b

specialize : (σ : Map Term Γ Δ) → ∀ {B l} → Forms B l → Forms (sub σ B) (replay σ l)
specialize σ (universe k) rewrite finiteSub σ (s k) = universe (walk terms σ k)
specialize σ (over p h) = over (specialize (lift terms σ) p) (Close.specialize σ h)

convert : ∀ {A B : Ty Γ} {l} → A ≃ B → Forms A l → Forms B l
convert (index {m = m} eq) (universe k) rewrite nfEq (succC eq) = universe m
convert (product eq) (over p h) = over (convert eq p) h

exact : ∀ {A : Ty Γ} {l m} → Forms A l → Forms A m → l ≡ m
exact (universe k) (universe .k) = refl
exact (over p h) (over q g) with exact p q
... | refl = Close.unique h g

-- One product at a time gives the same level as closing both inputs.
row : ∀ (k : R.Index Γ) → Forms (Π (U k)) (single (R.level (s k)))
row k rewrite sym (R.stable (normal (s k))) = over (universe k) (Close.ordinary _)

whole : ∀ (k : J.Table Γ) → Forms (Π (Π (U k))) (J.bound (s k))
whole k rewrite sym (Products.sameBound (R.read (s k))) = over (row k) (Close.ordinary _)

partial : ∀ (k : J.Table Γ) (a : Term Γ nat) →
          Forms (Π (U k) [ a ]) (single (J.row a (s k)))
partial k a = specialize (cons a var) (row k)

-- A level inferred from formation is already normalized. This also
-- gives the exact level when the outer product binds an unused name.
fixed : ∀ {A : Ty Γ} {l} → Forms A l → replay var l ≡ l
fixed {A = A} p with specialize var p
... | q rewrite identity (λ _ → refl) A = exact q p

unused : ∀ {A : Ty Γ} {l} → Forms A l → Forms (Π (sub Products.shift A)) l
unused {l = l} p with over (specialize Products.shift p) (Close.outside l)
... | q rewrite fixed p = q

-- A fresh check either supplies a formation derivation or rules out
-- every level for this type in the fragment.
infer : (A : Ty Γ) → Decide (Σ (Bound Γ) (Forms A))
infer (U k) = yes (_ , universe k)
infer (Π B) with infer B
... | no n = no (λ { (_ , over q _) → n (_ , q) })
... | yes (l , p) with Close.decide l
...   | yes (b , h) = yes (b , over p h)
...   | no n = no (λ { (b , over q h) → n (b , moveLevel (exact q p) h) })
  where
  moveLevel : ∀ {a b c} → a ≡ b → Close.Closes a c → Close.Closes b c
  moveLevel refl h = h
