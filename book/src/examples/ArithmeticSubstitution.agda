{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ArithmeticSubstitution where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Nat using (_+_)
open import RawTerms true
open import RawTyping true using (Context; param; local; env; Lookup; hereP; hereD; skipP; skipD;
  Renames; module Renames; liftP; liftD; weakenP; weakenD; module Renaming; module Substitution)
import RawDefinitions true as D
open import ArithmeticScope using (Prefix; Fixed; module With)
import ArithmeticConversion as A
import FunctionTerms as F

-- A renaming must send each arithmetic declaration to its slot under the new suffix.
data Moves (Γ Δ : Context) (ρ : Ren) : Set where
  moves : ∀ k j → Prefix k Γ → Prefix j Δ → (∀ i → ρ (k + i) ≡ j + i) → Renames Γ Δ ρ → Moves Γ Δ ρ

names′ : ∀ {Γ Δ ρ} → Moves Γ Δ ρ → Renames Γ Δ ρ
names′ (moves _ _ _ _ _ m) = m

moveP : ∀ {Γ Δ ρ} A → Moves Γ Δ ρ → Moves (param Γ A) (param Δ (ren ρ A)) (liftR inner ρ)
moveP A (moves k j p q fixed m) = moves (suc k) (suc j) p q (λ i → cong suc (fixed i)) (liftP A m)

moveD : ∀ {Γ Δ ρ} A v → Moves Γ Δ ρ →
        Moves (local Γ A v) (local Δ (ren ρ A) (ren ρ v)) (liftR inner ρ)
moveD A v (moves k j p q fixed m) = moves (suc k) (suc j) p q (λ i → cong suc (fixed i)) (liftD A v m)

module Under (Law : F.Term → F.Term → Set) where
  open With Law
  retarget : ∀ {e t u x y} → t ≡ x → u ≡ y → Compare e t u → Compare e x y
  retarget refl refl c = c

  rename : ∀ {Γ Δ ρ t u} → Moves Γ Δ ρ → Compare (env Γ) t u → Compare (env Δ) (ren ρ t) (ren ρ u)
  rename {Γ} {Δ} {ρ} {t} {u} (moves k j p q fixed m) c =
    retarget (D.asRenaming ρ t) (D.asRenaming ρ u)
      (move k j Γ Δ (λ i → var (ρ i)) p q defs (λ i → cong var (fixed i)) c)
    where
      defs : D.Respects (env Γ) (env Δ) (λ i → var (ρ i))
      defs {v = v} h = D.trans (D.unfold (Renames.body m h)) (D.raw (D.equality (sym (D.asRenaming ρ v))))

  open Renaming Compare Moves (λ m → Renames.position (names′ m)) moveP moveD rename

  -- The images may themselves need arithmetic conversion to type-check.
  record Gives (Γ Δ : Context) (σ : Sub) : Set where
    field
      k j : Nat
      source : Prefix k Γ
      target : Prefix j Δ
      fixed : Fixed k j σ
      defs : D.Respects (env Γ) (env Δ) σ
      typed : ∀ {i A} → Lookup Γ i A → Δ J.⊢ σ i ∶ sub σ A

  open Gives

  weakerP : ∀ {j Δ A} → Prefix j Δ → Moves Δ (param Δ A) suc
  weakerP {j} q = moves j (suc j) q q (λ _ → refl) weakenP

  weakerD : ∀ {j Δ A v} → Prefix j Δ → Moves Δ (local Δ A v) suc
  weakerD {j} q = moves j (suc j) q q (λ _ → refl) weakenD

  raised : ∀ σ t → sub (liftS inner σ) (ren suc t) ≡ ren suc (sub σ t)
  raised σ = D.expandShift σ (liftS inner σ) (λ _ → refl)

  giveP : ∀ {Γ Δ σ} A → Gives Γ Δ σ → Gives (param Γ A) (param Δ (sub σ A)) (liftS inner σ)
  k (giveP A m) = suc (k m)
  j (giveP A m) = suc (j m)
  source (giveP A m) = source m
  target (giveP A m) = target m
  fixed (giveP A m) i = cong (ren suc) (fixed m i)
  defs (giveP A m) = D.underAssumption _ (defs m)
  typed (giveP {σ = σ} A m) hereP = cast (sym (raised σ A)) (J.variable′ hereP)
  typed (giveP {σ = σ} A m) (skipP {B = B} p) =
    cast (sym (raised σ B)) (renameTyped (weakerP {j m} (target m)) (typed m p))

  giveD : ∀ {Γ Δ σ} A v → Gives Γ Δ σ →
          Gives (local Γ A v) (local Δ (sub σ A) (sub σ v)) (liftS inner σ)
  k (giveD A v m) = suc (k m)
  j (giveD A v m) = suc (j m)
  source (giveD A v m) = source m
  target (giveD A v m) = target m
  fixed (giveD A v m) i = cong (ren suc) (fixed m i)
  defs (giveD A v m) = D.underDefinition _ v (defs m)
  typed (giveD {σ = σ} A v m) hereD = cast (sym (raised σ A)) (J.variable′ hereD)
  typed (giveD {σ = σ} A v m) (skipD {B = B} p) =
    cast (sym (raised σ B)) (renameTyped (weakerD {j m} (target m)) (typed m p))

  open Substitution Compare Gives typed (λ m _ → giveP _ m) (λ m _ _ → giveD _ _ m)
    (λ m _ _ → move (k m) (j m) _ _ _ (source m) (target m) (defs m) (fixed m)) public

  initializer : ∀ k {Γ A v} → Prefix k Γ → Γ J.⊢ v ∶ A → Gives (local Γ A v) Γ (single v)
  k (initializer n p x) = suc n
  j (initializer n p x) = n
  source (initializer n p x) = p
  target (initializer n p x) = p
  fixed (initializer n p x) i = refl
  defs (initializer n {v = v} p x) = D.discharge v
  typed (initializer n {A = A} {v} p x) hereD = cast (sym (D.dropRaised v A)) x
  typed (initializer n {v = v} p x) (skipD {B = B} q) = cast (sym (D.dropRaised v B)) (J.variable′ q)

  -- Only a binder added after the fixed prefix may be discharged.
  inline : ∀ k {Γ A v t T} → Prefix k Γ → Γ J.⊢ Let A v t ∶ T → Γ J.⊢ t [ v ] ∶ T
  inline n p (J.let′ _ x body) = substitute (initializer n p x) body
  inline n p (J.convert t b e) = J.convert (inline n p t) b e

  -- Inline the second definition while the first name is still in scope.
  inlineBoth : ∀ k {Γ A B v w t T} → Prefix k Γ →
        Γ J.⊢ Let A v (Let B w t) ∶ T → Γ J.⊢ (t [ w ]) [ v ] ∶ T
  inlineBoth n p (J.let′ _ x body) = substitute (initializer n p x) (inline (suc n) p body)
  inlineBoth n p (J.convert t b e) = J.convert (inlineBoth n p t) b e

open Under A.Equation public
