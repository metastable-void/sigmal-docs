{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module NaturalNormalForms where

data Type : Set where
  nat : Type
  _⇒_ : Type → Type → Type

infixr 20 _⇒_

data Context : Set where
  empty : Context
  extend : Context → Type → Context

data Var : Context → Type → Set where
  here  : ∀ {Γ A} → Var (extend Γ A) A
  there : ∀ {Γ A B} → Var Γ A → Var (extend Γ B) A

-- Normal forms for the fragment with a nondependent natural-number recursor.
mutual
  data Normal (Γ : Context) : Type → Set where
    neutral : ∀ {A} → Neutral Γ A → Normal Γ A
    zero    : Normal Γ nat
    succ    : Normal Γ nat → Normal Γ nat
    lambda  : ∀ {A B} → Normal (extend Γ A) B → Normal Γ (A ⇒ B)

  data Neutral (Γ : Context) : Type → Set where
    var  : ∀ {A} → Var Γ A → Neutral Γ A
    app  : ∀ {A B} → Neutral Γ (A ⇒ B) → Normal Γ A → Neutral Γ B
    elim : ∀ {A} → Normal Γ A → Normal Γ (nat ⇒ A ⇒ A) →
           Neutral Γ nat → Neutral Γ A

data Empty : Set where

noClosedNeutral : ∀ {A} → Neutral empty A → Empty
noClosedNeutral (var ())
noClosedNeutral (app f _) = noClosedNeutral f
noClosedNeutral (elim _ _ n) = noClosedNeutral n

data Numeral {Γ : Context} : Normal Γ nat → Set where
  nzero : Numeral zero
  nsucc : ∀ {n} → Numeral n → Numeral (succ n)

absurd : ∀ {A : Set} → Empty → A
absurd ()

closedNumeral : (v : Normal empty nat) → Numeral v
closedNumeral (neutral t) = absurd (noClosedNeutral t)
closedNumeral zero = nzero
closedNumeral (succ n) = nsucc (closedNumeral n)

-- An opaque function is an input to the judgment.
opaqueCall : Normal (extend empty (nat ⇒ nat)) nat
opaqueCall = neutral (app (var here) zero)

opaqueSuccessorIsNotNumeral : Numeral (succ opaqueCall) → Empty
opaqueSuccessorIsNotNumeral (nsucc ())
