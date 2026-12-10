{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module NaturalEvaluation where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Equality using (_≡_; refl)
open import NaturalNormalForms using (Type; nat; _⇒_; Context; empty; extend; Var; here; there; Empty)

data Term (Γ : Context) : Type → Set where
  var  : ∀ {A} → Var Γ A → Term Γ A
  z    : Term Γ nat
  s    : Term Γ nat → Term Γ nat
  lam  : ∀ {A B} → Term (extend Γ A) B → Term Γ (A ⇒ B)
  app  : ∀ {A B} → Term Γ (A ⇒ B) → Term Γ A → Term Γ B
  bind : ∀ {A B} → Term Γ A → Term (extend Γ A) B → Term Γ B
  recN : ∀ {A} → Term Γ A → Term Γ (nat ⇒ A ⇒ A) → Term Γ nat → Term Γ A

mutual
  data Value : Type → Set where
    num     : Nat → Value nat
    closure : ∀ {Γ A B} → Term (extend Γ A) B → Env Γ → Value (A ⇒ B)

  data Env : Context → Set where
    nil  : Env empty
    snoc : ∀ {Γ A} → Env Γ → Value A → Env (extend Γ A)

lookup : ∀ {Γ A} → Var Γ A → Env Γ → Value A
lookup here (snoc ρ v) = v
lookup (there x) (snoc ρ _) = lookup x ρ

mutual
  data Eval {Γ} (ρ : Env Γ) : ∀ {A} → Term Γ A → Value A → Set where
    variable′ : ∀ {A} {x : Var Γ A} → Eval ρ (var x) (lookup x ρ)
    zero′     : Eval ρ z (num zero)
    succ′     : ∀ {t n} → Eval ρ t (num n) → Eval ρ (s t) (num (suc n))
    lambda′   : ∀ {A B} {body : Term (extend Γ A) B} → Eval ρ (lam body) (closure body ρ)
    apply′    : ∀ {A B} {f : Term Γ (A ⇒ B)} {a g x v} →
                Eval ρ f g → Eval ρ a x → Call g x v → Eval ρ (app f a) v
    let′      : ∀ {A B} {a : Term Γ A} {body : Term (extend Γ A) B} {x v} →
                Eval ρ a x → Eval (snoc ρ x) body v → Eval ρ (bind a body) v
    recurse′  : ∀ {A} {base : Term Γ A} {step arg b f n v} →
                Eval ρ base b → Eval ρ step f → Eval ρ arg (num n) →
                Iter f b n v → Eval ρ (recN base step arg) v

  data Call {A B} : Value (A ⇒ B) → Value A → Value B → Set where
    enter : ∀ {Γ} {ρ : Env Γ} {body x v} →
            Eval (snoc ρ x) body v → Call (closure body ρ) x v

  data Iter {A} (step : Value (nat ⇒ A ⇒ A)) (base : Value A) : Nat → Value A → Set where
    start : Iter step base zero base
    next  : ∀ {n ih f v} → Iter step base n ih →
            Call step (num n) f → Call f ih v → Iter step base (suc n) v

-- A finite observation has a derivation and a result usable at its type.
record Witness {A : Type} (P Q : Value A → Set) : Set where
  constructor done
  pattern
  field
    result     : Value A
    derivation : P result
    usable     : Q result

Good : (A : Type) → Value A → Set
Good nat v = ⊤
Good (A ⇒ B) f = (x : Value A) → Good A x → Witness (Call f x) (Good B)

data GoodEnv : ∀ {Γ} → Env Γ → Set where
  empty′  : GoodEnv nil
  extend′ : ∀ {Γ A} {ρ : Env Γ} {v : Value A} →
            GoodEnv ρ → Good A v → GoodEnv (snoc ρ v)

lookupGood : ∀ {Γ A} (x : Var Γ A) {ρ} → GoodEnv ρ → Good A (lookup x ρ)
lookupGood here (extend′ _ vGood) = vGood
lookupGood (there x) (extend′ ρGood _) = lookupGood x ρGood

iterGood : ∀ {A} {f : Value (nat ⇒ A ⇒ A)} {b} (n : Nat) →
           Good (nat ⇒ A ⇒ A) f → Good A b → Witness (Iter f b n) (Good A)
iterGood zero fGood bGood = done _ start bGood
iterGood (suc n) fGood bGood with iterGood n fGood bGood | fGood (num n) tt
... | done ih smaller ihGood | done f first fUsable with fUsable ih ihGood
...   | done v second vGood = done v (next smaller first second) vGood

termGood : ∀ {Γ A} (t : Term Γ A) {ρ} → GoodEnv ρ → Witness (Eval ρ t) (Good A)
termGood (var x) ρGood = done _ variable′ (lookupGood x ρGood)
termGood z ρGood = done _ zero′ tt
termGood (s t) ρGood with termGood t ρGood
... | done (num n) ev _ = done _ (succ′ ev) tt
termGood (lam body) ρGood = done _ lambda′ λ x xGood →
  let open Witness (termGood body (extend′ ρGood xGood))
  in done result (enter derivation) usable
termGood (app f a) ρGood with termGood f ρGood | termGood a ρGood
... | done g ef gGood | done x ea xGood with gGood x xGood
...   | done v call vGood = done v (apply′ ef ea call) vGood
termGood (bind a body) ρGood with termGood a ρGood
... | done x ea xGood with termGood body (extend′ ρGood xGood)
...   | done v eb vGood = done v (let′ ea eb) vGood
termGood (recN base step arg) ρGood with termGood base ρGood | termGood step ρGood | termGood arg ρGood
... | done b eb bGood | done f ef fGood | done (num n) en _ with iterGood n fGood bGood
...   | done v iter vGood = done v (recurse′ eb ef en iter) vGood

closedNat : (t : Term empty nat) → Σ Nat (λ n → Eval nil t (num n))
closedNat t with termGood t empty′
... | done (num n) ev _ = n , ev

three : Term empty nat
three = s (s (s z))

doubleThree : Term empty nat
doubleThree = bind three (recN z (lam (lam (s (s (var here))))) (var here))

observed : fst (closedNat doubleThree) ≡ 6
observed = refl

-- The recursion result can itself be a function.
addThree : Term empty (nat ⇒ nat)
addThree = recN (lam (var here))
                (lam (lam (lam (s (app (var (there here)) (var here))))))
                three

higherOrder : fst (closedNat (app addThree (s (s z)))) ≡ 5
higherOrder = refl

mutual
  evalDet : ∀ {Γ A} {ρ : Env Γ} {t : Term Γ A} {v w} →
            Eval ρ t v → Eval ρ t w → v ≡ w
  evalDet variable′ variable′ = refl
  evalDet zero′ zero′ = refl
  evalDet (succ′ p) (succ′ q) with evalDet p q
  ... | refl = refl
  evalDet lambda′ lambda′ = refl
  evalDet (apply′ p q c) (apply′ p′ q′ c′) with evalDet p p′ | evalDet q q′
  ... | refl | refl = callDet c c′
  evalDet (let′ p q) (let′ p′ q′) with evalDet p p′
  ... | refl = evalDet q q′
  evalDet (recurse′ b f n i) (recurse′ b′ f′ n′ i′) with evalDet b b′ | evalDet f f′ | evalDet n n′
  ... | refl | refl | refl = iterDet i i′

  callDet : ∀ {A B} {f : Value (A ⇒ B)} {x v w} →
            Call f x v → Call f x w → v ≡ w
  callDet (enter p) (enter q) = evalDet p q

  iterDet : ∀ {A} {f : Value (nat ⇒ A ⇒ A)} {b n v w} →
            Iter f b n v → Iter f b n w → v ≡ w
  iterDet start start = refl
  iterDet (next i f c) (next i′ f′ c′) with iterDet i i′ | callDet f f′
  ... | refl | refl = callDet c c′

predecessorThree : Term empty nat
predecessorThree = recN z (lam (lam (var (there here)))) three

predecessorIsTwo : fst (closedNat predecessorThree) ≡ 2
predecessorIsTwo = refl

cannotReturnThree : Eval nil predecessorThree (num 3) → Empty
cannotReturnThree alternative with evalDet (snd (closedNat predecessorThree)) alternative
... | ()
