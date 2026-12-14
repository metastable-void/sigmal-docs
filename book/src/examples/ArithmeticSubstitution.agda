{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ArithmeticSubstitution where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Nat using (_+_)
open import RawTerms true
open import RawTyping true using (Context; param; local; env; Lookup; hereP; hereD; skipP; skipD;
  Renames; module Renames; liftP; liftD; weakenP; weakenD; module Renaming; module Substitution; Field; head; next; Valid; lookupFormed; maxN)
import RawTyping true as T
import RawConversion true as C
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

  open Renaming Compare Moves (λ m → Renames.position (names′ m)) moveP moveD rename public using (renameTyped)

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

  argument : ∀ l {Γ A x} → Prefix l Γ → Γ J.⊢ x ∶ A → Gives (param Γ A) Γ (single x)
  k (argument l p x) = suc l
  j (argument l p x) = l
  source (argument l p x) = p
  target (argument l p x) = p
  fixed (argument l p x) i = refl
  defs (argument l {x = x} p a) = D.supply x
  typed (argument l {A = A} {x} p a) hereP = cast (sym (D.dropRaised x A)) a
  typed (argument l {x = x} p a) (skipP {B = B} q) = cast (sym (D.dropRaised x B)) (J.variable′ q)

  initializer : ∀ k {Γ A v} → Prefix k Γ → Γ J.⊢ v ∶ A → Gives (local Γ A v) Γ (single v)
  k (initializer n p x) = suc n
  j (initializer n p x) = n
  source (initializer n p x) = p
  target (initializer n p x) = p
  fixed (initializer n p x) i = refl
  defs (initializer n {v = v} p x) = D.discharge v
  typed (initializer n {A = A} {v} p x) hereD = cast (sym (D.dropRaised v A)) x
  typed (initializer n {v = v} p x) (skipD {B = B} q) = cast (sym (D.dropRaised v B)) (J.variable′ q)

  -- An initializer may need arithmetic conversion. Only the types of variables
  -- need to be well formed when we descend into the body of a Let.
  Known : Context → Set
  Known Γ = ∀ {i A} → Lookup Γ i A → J.Formed Γ A

  known : ∀ {Γ} → Valid Γ → Known Γ
  known g q = J.atLevel _ (copy (T.Formed.formation (lookupFormed g q)))

  extendP : ∀ {n Γ A i} → Prefix n Γ → Known Γ → Γ J.⊢ A ∶ C.U i → Known (param Γ A)
  extendP {n} p g a hereP = J.atLevel _ (renameTyped (weakerP {n} p) a)
  extendP {n} p g a (skipP q) = J.atLevel _ (renameTyped (weakerP {n} p) (J.Formed.formation (g q)))

  extend : ∀ {n Γ A v i} → Prefix n Γ → Known Γ → Γ J.⊢ A ∶ C.U i → Known (local Γ A v)
  extend {n} p g a hereD = J.atLevel _ (renameTyped (weakerD {n} p) a)
  extend {n} p g a (skipD q) = J.atLevel _ (renameTyped (weakerD {n} p) (J.Formed.formation (g q)))

  fieldType : ∀ n {e h Γ ks R i r k A} → Prefix n Γ → J.Row h Γ ks R i →
              (∀ {j B} → Field e r j R B → Γ J.⊢ Get e j r ∶ B) → Field e r k R A → J.Formed Γ A
  fieldType n p (J.column _ a _) proj head = J.atLevel _ a
  fieldType n p (J.column _ a b) proj (next q) =
    fieldType n p (subRow (argument n p (proj head)) b) (λ t → proj (next t)) q

  formed : ∀ n {Γ t T} → Prefix n Γ → Known Γ → Γ J.⊢ t ∶ T → J.Formed Γ T
  formed n p g (J.variable′ q) = g q
  formed n p g (J.universe′ i) = J.atLevel _ (J.universe′ (suc i))
  formed n p g (J.product {i = i} {j} _ _) = J.atLevel _ (J.universe′ (maxN i j))
  formed n p g (J.lambda a b t) = J.atLevel _ (J.product a b)
  formed n p g (J.apply′ f x) with J.productParts (J.Formed.formation (formed n p g f))
  ... | C.both _ (J.atLevel j b) = J.atLevel j (substitute (argument n p x) b)
  formed n p g (J.let′ a x t) = J.atLevel _ (substitute (initializer n p x)
    (J.Formed.formation (formed (suc n) p (extend {n} p g a) t)))
  formed n p g (J.convert t b c) = J.atLevel _ b
  formed n p g (J.table′ {i = i} _) = J.atLevel _ (J.universe′ i)
  formed n p g (J.literal′ _ t _ _ _) = J.atLevel _ t
  formed n p g (J.get′ h r q) = fieldType n p h (J.get′ h r) q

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
