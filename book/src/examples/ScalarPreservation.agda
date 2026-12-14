{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ScalarPreservation where

open import Agda.Builtin.Bool using (true; false)
open import Agda.Builtin.Nat using (_<_; _-_)
open import Agda.Builtin.Maybe using (just)
open import FunctionTerms
open import FunctionTyping using (_⊢_∶_; Valid; Assigns; substitute; convert; apply′;
                                 typeFormed; module Formed; unique; betaTyped)
open import FunctionNormalization using (module WithBudget)
open import FunctionConversion using (U; both)
open import FamilyConstructors using (ready)
open import ResolvedKeyConversion using (base)
open import ScalarInstall using (Γ; N; _⇒_)
open import ScalarSteps
open import ScalarAssignments using (module Check)
import ScalarBranch as B
import NumericKeys as M
open import ScalarTree as Tree using (choose)

valid : Valid Γ
valid = base (WithBudget.replay 6 Γ (U 0) N) refl

Preserves : Term → Term → Set
Preserves v w = ∀ {A} → Γ ⊢ v ∶ A → Γ ⊢ w ∶ A

-- The original typing may already use conversion.
atType : ∀ {v w T} → Γ ⊢ v ∶ T → Γ ⊢ w ∶ T → Preserves v w
atType left right p = convert right (Formed.formation (typeFormed valid p)) (unique left p)

head : ∀ {v w x} → Preserves v w → Preserves (App v x) (App w x)
head h (apply′ u x) = apply′ (h u) x
head h (convert p t eq) = convert (head h p) t eq

same : ∀ {r s : Term} → ready (just r) ≡ ready (just s) → r ≡ s
same refl = refl

module Replay (T x g : Term) (formed : Γ ⊢ T ∶ U 0) (a : Γ ⊢ x ∶ T) (f : Γ ⊢ g ∶ N ⇒ T) where
  open Check T x g formed a f

  module Instance (A b h n : Term) where
    τ = B.fill A b h n
    υ = images (sub δ A) (sub δ b) (sub δ h) (sub δ n)

    sameSlot : ∀ i → sub δ (τ i) ≡ υ i
    sameSlot 0 = refl
    sameSlot 1 = refl
    sameSlot 2 = refl
    sameSlot 3 = refl
    sameSlot 4 = refl
    sameSlot (suc (suc (suc (suc (suc i))))) = refl

    -- Use the same checked assignment at both ends of the generated equation.
    apply : ∀ {v w D} → Assigns Δ Γ υ → Δ ⊢ v ∶ D → Δ ⊢ w ∶ D →
            Preserves (sub δ (sub τ v)) (sub δ (sub τ w))
    apply {v} {w} m p q rewrite subSub δ τ υ sameSlot v | subSub δ τ υ sameSlot w =
      atType (substitute m p) (substitute m q)

  keeps : ∀ {v w} (p : C._↝_ v w) → Safe p → Preserves (sub δ v) (sub δ w)
  keeps (C.atZero A b h e) m rewrite same (sym e ∙ F.atZero) =
    Instance.apply A b h B.Z m baseCall baseResult
  keeps (C.atNext A b h n e) m rewrite same (sym e ∙ F.atNext) =
    Instance.apply A b h n m stepCall stepResult
  keeps (C.beta {t = t} {x = u}) _ rewrite subSingle δ t u = betaTyped valid
  keeps (C.head p) q = head (keeps p q)
  keeps (C._then_ p q) (both i j) h = keeps q j (keeps p i h)

-- Only checked branch traces, ordinary beta and their composition enter a replay.
infix 4 _↝_
infixr 5 _then_
data _↝_ : Term → Term → Set where
  branch : ∀ {T x g v w} (formed : Γ ⊢ T ∶ U 0) (a : Γ ⊢ x ∶ T) (f : Γ ⊢ g ∶ N ⇒ T)
    (p : C._↝_ v w) → Check.Safe T x g formed a f p →
    sub (ScalarInstall.σ T x g) v ↝ sub (ScalarInstall.σ T x g) w
  beta : ∀ {A B t x} → App (Lam A B t) x ↝ (t [ x ])
  _then_ : ∀ {v w z} → v ↝ w → w ↝ z → v ↝ z

along : ∀ {a b c} → a ↝ b → b ≡ c → a ↝ c
along p refl = p

steps : ∀ {v w} → v ↝ w → Tree._↝_ v w
steps (branch {T} {x} {g} _ _ _ p _) = Tree.Install.lift (ScalarInstall.σ T x g) p
steps beta = Tree.beta
steps (p then q) = Tree._then_ (steps p) (steps q)

preserves : ∀ {v w} → v ↝ w → Preserves v w
preserves (branch {T} {x} {g} h a f p q) = Replay.keeps T x g h a f p q
preserves beta = betaTyped valid
preserves (p then q) t = preserves q (preserves p t)

module At {T x g : Term} (formed : Γ ⊢ T ∶ U 0) (a : Γ ⊢ x ∶ T) (f : Γ ⊢ g ∶ N ⇒ T) where
  open Check T x g formed a f using (δ; checked)
  open Tree.At T x g using (numeralAt)

  resultAt : ∀ k n → App (choose T x g k) (M.numeral n) ↝ sub δ (C.select (n < k) (n - k))
  resultAt k n with branch formed a f (C.computes k n) (checked k n)
  ... | p rewrite numeralAt k | numeralAt n = p

  below : ∀ k n → (n < k) ≡ true → App (choose T x g k) (M.numeral n) ↝ x
  below k n test with resultAt k n
  ... | p rewrite test = p

  above : ∀ k n → (n < k) ≡ false → App (choose T x g k) (M.numeral n) ↝ App g (M.numeral (n - k))
  above k n test with resultAt k n
  ... | p rewrite test = along p (cong (App g) (numeralAt (n - k)))
