{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

open import Agda.Builtin.Bool using (Bool; true)
module RawTerms (records : Bool) where

-- Only the raw calculus with records can form literal and projection nodes.
data Enabled : Bool → Set where
  on : Enabled true

open import Agda.Builtin.Nat public using (Nat; zero; suc)
open import Agda.Builtin.Equality public using (_≡_; refl)
open import Agda.Builtin.List public using (List; []; _∷_)

cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x x′ y y′} →
        x ≡ x′ → y ≡ y′ → f x y ≡ f x′ y′
cong₂ f refl refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

_∙_ : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
refl ∙ p = p

-- Variable zero refers to the nearest binder. An index beyond the current binders is free.
-- Each field of a core form is in the enclosing scope or under one binder.
data Scope : Set where outer inner : Scope
data Form : Set where
  universe constant : Nat → Form
  pi lam app def : Form
  literal : Enabled records → List Nat → Form
  project : Enabled records → Nat → Form
  rowEnd : Enabled records → Form
  rowField : Enabled records → Nat → Form

slots : List Nat → List Scope
slots [] = []
slots (_ ∷ ks) = outer ∷ slots ks

scopes : Form → List Scope
scopes (universe _) = []
scopes (constant _) = []
scopes (literal _ ks) = outer ∷ slots ks
scopes (project _ _) = outer ∷ []
scopes (rowEnd _) = []
scopes (rowField _ _) = outer ∷ inner ∷ []
scopes pi  = outer ∷ inner ∷ []
scopes lam = outer ∷ inner ∷ inner ∷ []
scopes app = outer ∷ outer ∷ []
scopes def = outer ∷ outer ∷ inner ∷ []

mutual
  data Term : Set where
    var  : Nat → Term
    node : (f : Form) → Fields (scopes f) → Term

  data Fields : List Scope → Set where
    end : Fields []
    _▹_ : ∀ {d ds} → Term → Fields ds → Fields (d ∷ ds)

infixr 8 _▹_
pattern Pi A B = node pi (A ▹ B ▹ end)
pattern Lam A B t = node lam (A ▹ B ▹ t ▹ end)
pattern App f a = node app (f ▹ a ▹ end)
pattern Let A v t = node def (A ▹ v ▹ t ▹ end)
pattern Rec e ks R xs = node (literal e ks) (R ▹ xs)
pattern Get e k t = node (project e k) (t ▹ end)
pattern RNil e = node (rowEnd e) end
pattern RCons e k A B = node (rowField e k) (A ▹ B ▹ end)

Ren = Nat → Nat
Sub = Nat → Term

liftR : Scope → Ren → Ren
liftR outer ρ i = ρ i
liftR inner ρ zero = zero
liftR inner ρ (suc i) = suc (ρ i)

record Traversal (E : Set) : Set where
  field
    at    : E → Nat → Term
    under : Scope → E → E

open Traversal

mutual
  walk : ∀ {E} → Traversal E → E → Term → Term
  walk w e (var i) = at w e i
  walk w e (node f ts) = node f (walkFields w e ts)

  walkFields : ∀ {ds E} → Traversal E → E → Fields ds → Fields ds
  walkFields w e end = end
  walkFields w e (_▹_ {d} t ts) = walk w (under w d e) t ▹ walkFields w e ts

names : Traversal Ren
at names ρ i = var (ρ i)
under names = liftR

ren : Ren → Term → Term
ren = walk names

renFields : ∀ {ds} → Ren → Fields ds → Fields ds
renFields = walkFields names

liftS : Scope → Sub → Sub
liftS outer σ i = σ i
liftS inner σ zero = var zero
liftS inner σ (suc i) = ren suc (σ i)

terms : Traversal Sub
at terms σ i = σ i
under terms = liftS

sub : Sub → Term → Term
sub = walk terms

subFields : ∀ {ds} → Sub → Fields ds → Fields ds
subFields = walkFields terms

consSub : Term → Sub → Sub
consSub x σ zero = x
consSub x σ (suc i) = σ i

single : Term → Sub
single a = consSub a var

_[_] : Term → Term → Term
t [ a ] = sub (single a) t

-- Composition follows from its variable case and stability under a fresh binder.
module Fusion {X Y Z : Set} (l : Traversal X) (r : Traversal Y) (u : Traversal Z)
  (Law : X → Y → Z → Set)
  (variableCase : ∀ x y z → Law x y z → ∀ i → walk l x (at r y i) ≡ at u z i)
  (underBinder : ∀ d x y z → Law x y z → Law (under l d x) (under r d y) (under u d z))
  where

  mutual
    term : ∀ x y z → Law x y z → ∀ t → walk l x (walk r y t) ≡ walk u z t
    term x y z law (var i) = variableCase x y z law i
    term x y z law (node f ts) = cong (node f) (fields x y z law ts)

    fields : ∀ {ds} x y z → Law x y z → (ts : Fields ds) →
             walkFields l x (walkFields r y ts) ≡ walkFields u z ts
    fields x y z law end = refl
    fields x y z law (_▹_ {d} t ts) = cong₂ _▹_
      (term (under l d x) (under r d y) (under u d z) (underBinder d x y z law) t)
      (fields x y z law ts)

renRenAt : (d : Scope) (ρ : Ren) (θ : Ren) (υ : Ren) →
  ((i : Nat) → ρ (θ i) ≡ υ i) → (i : Nat) →
  (liftR d ρ) ((liftR d θ) i) ≡ (liftR d υ) i
renRenAt outer ρ θ υ law i = law i
renRenAt inner ρ θ υ law zero = refl
renRenAt inner ρ θ υ law (suc i) =
  cong suc (law i)

open Fusion names names names (λ ρ θ υ → ∀ i → ρ (θ i) ≡ υ i)
  (λ ρ θ υ e i → cong var (e i)) renRenAt public using () renaming (term to renRen)

subRenAt : (d : Scope) (σ : Sub) (ρ : Ren) (τ : Sub) →
  ((i : Nat) → σ (ρ i) ≡ τ i) → (i : Nat) →
  (liftS d σ) ((liftR d ρ) i) ≡ (liftS d τ) i
subRenAt outer σ ρ τ law i = law i
subRenAt inner σ ρ τ law zero = refl
subRenAt inner σ ρ τ law (suc i) =
  cong (ren suc) (law i)

open Fusion terms names terms (λ σ ρ τ → ∀ i → σ (ρ i) ≡ τ i)
  (λ σ ρ τ e i → e i) subRenAt public using () renaming (term to subRen)

renSubAt : (d : Scope) (ρ : Ren) (σ : Sub) (τ : Sub) →
  ((i : Nat) → ren ρ (σ i) ≡ τ i) → (i : Nat) →
  ren (liftR d ρ) ((liftS d σ) i) ≡ (liftS d τ) i
renSubAt outer ρ σ τ law i = law i
renSubAt inner ρ σ τ law zero = refl
renSubAt inner ρ σ τ law (suc i) =
  renRen (liftR inner ρ) suc (λ j → suc (ρ j)) (λ j → refl) (σ i)
  ∙ (sym (renRen suc ρ (λ j → suc (ρ j)) (λ j → refl) (σ i))
  ∙ cong (ren suc) (law i))

open Fusion names terms terms (λ ρ σ τ → ∀ i → ren ρ (σ i) ≡ τ i)
  (λ ρ σ τ e i → e i) renSubAt public using () renaming (term to renSub)

subSubAt : (d : Scope) (τ : Sub) (σ : Sub) (υ : Sub) →
  ((i : Nat) → sub τ (σ i) ≡ υ i) → (i : Nat) →
  sub (liftS d τ) ((liftS d σ) i) ≡ (liftS d υ) i
subSubAt outer τ σ υ law i = law i
subSubAt inner τ σ υ law zero = refl
subSubAt inner τ σ υ law (suc i) =
  subRen (liftS inner τ) suc (λ j → ren suc (τ j)) (λ j → refl) (σ i)
  ∙ (sym (renSub suc τ (λ j → ren suc (τ j)) (λ j → refl) (σ i))
  ∙ cong (ren suc) (law i))

open Fusion terms terms terms (λ τ σ υ → ∀ i → sub τ (σ i) ≡ υ i)
  (λ τ σ υ e i → e i) subSubAt public using () renaming (term to subSub)

liftId : (d : Scope) (σ : Sub) → ((i : Nat) → σ i ≡ var i) →
         (i : Nat) → liftS d σ i ≡ var i
liftId outer σ law i = law i
liftId inner σ law zero = refl
liftId inner σ law (suc i) = cong (ren suc) (law i)

mutual
  subId : (σ : Sub) → ((i : Nat) → σ i ≡ var i) → (t : Term) → sub σ t ≡ t
  subId σ law (var i) = law i
  subId σ law (node f ts) = cong (node f) (subIdFields σ law ts)

  subIdFields : ∀ {ds} (σ : Sub) → ((i : Nat) → σ i ≡ var i) →
    (ts : Fields ds) → subFields σ ts ≡ ts
  subIdFields σ law end = refl
  subIdFields σ law (_▹_ {d} t ts) = cong₂ _▹_
    (subId (liftS d σ) (liftId d σ law) t) (subIdFields σ law ts)

renWeaken : ∀ ρ t → ren (liftR inner ρ) (ren suc t) ≡ ren suc (ren ρ t)
renWeaken ρ t = renRen (liftR inner ρ) suc (λ i → suc (ρ i)) (λ i → refl) t ∙
                sym (renRen suc ρ (λ i → suc (ρ i)) (λ i → refl) t)

renSingle : (ρ : Ren) (t a : Term) →
            ren ρ (t [ a ]) ≡ (ren (liftR inner ρ) t [ ren ρ a ])
renSingle ρ t a =
  renSub ρ (single a) rhs (λ i → refl) t ∙
  sym (subRen (single (ren ρ a)) (liftR inner ρ) rhs atIndex t)
  where
    rhs : Sub
    rhs i = ren ρ (single a i)
    atIndex : (i : Nat) → single (ren ρ a) (liftR inner ρ i) ≡ rhs i
    atIndex zero = refl
    atIndex (suc _) = refl

subSingle : (σ : Sub) (t a : Term) →
            sub σ (t [ a ]) ≡ (sub (liftS inner σ) t [ sub σ a ])
subSingle σ t a =
  subSub σ (single a) rhs (λ i → refl) t ∙
  sym (subSub (single (sub σ a)) (liftS inner σ) rhs atIndex t)
  where
    rhs : Sub
    rhs i = sub σ (single a i)
    atIndex : (i : Nat) → sub (single (sub σ a)) (liftS inner σ i) ≡ rhs i
    atIndex zero = refl
    atIndex (suc i) = subRen (single (sub σ a)) suc var (λ j → refl) (σ i)
                    ∙ subId var (λ j → refl) (σ i)
