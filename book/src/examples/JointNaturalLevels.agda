{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module JointNaturalLevels where

open import Agda.Builtin.Nat using (zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import FunctionTerms using (_≡_; refl; sym; cong; _∙_)
open import NaturalNormalForms using (Context; empty; extend; Var; nat; _⇒_; here; there)
open import NaturalEvaluation using (Term; var; z; s; app; lam; recN)
open import NaturalConversion using (Map; _≈_; chain; walk; terms; names; lift; fromEq)
import NaturalConversion as C
open import OpenNaturalConversion using (nf; nfEq; normalize; result; renameEq; renameId)
import RecursiveLevels as R

private variable
  Γ Δ : Context

More : Context → Context
More Γ = extend Γ nat

Table : Context → Set
Table Γ = R.Index (More Γ)

swap : Map Var (More (More Γ)) (More (More Γ))
swap here = there here
swap (there here) = here
swap (there (there x)) = there (there x)

transpose : Table Γ → Table Γ
transpose = walk names swap

together : Map Var (More (More Γ)) (More Γ)
together here = here
together (there x) = x

diagonal : Table Γ → R.Index Γ
diagonal = walk names together

assign : Map Term Γ Δ → Table Γ → Table Δ
assign σ = R.assign (lift terms σ)

private
  transposeAssign : (σ : Map Term Γ Δ) (t : Table Γ) →
                    transpose (assign σ t) ≡ assign σ (transpose t)
  transposeAssign {Γ} σ t =
    C.AfterSub.fusion names refl C.shiftRen {υ = λ x → lift terms (lift terms σ) (swap x)} point t ∙
    sym (C.AfterRename.fusion terms {υ = λ x → lift terms (lift terms σ) (swap x)} (λ _ → refl) t)
    where
    point : ∀ {A} (x : Var (More (More Γ)) A) →
            walk names swap (lift terms (lift terms σ) x) ≡ lift terms (lift terms σ) (swap x)
    point here = refl
    point (there here) = refl
    point (there (there x)) =
      C.AfterRename.fusion names {υ = λ y → swap (there y)} (λ _ → refl) (walk names there (σ x)) ∙
      (C.AfterRename.fusion names {υ = λ y → there (there y)} (λ _ → refl) (σ x) ∙
       sym (C.AfterRename.fusion names {υ = λ y → there (there y)} (λ _ → refl) (σ x)))

  diagonalAssign : (σ : Map Term Γ Δ) (t : Table Γ) →
                   diagonal (assign σ t) ≡ R.assign σ (diagonal t)
  diagonalAssign {Γ} σ t =
    C.AfterSub.fusion names refl C.shiftRen {υ = λ x → lift terms σ (together x)} point t ∙
    sym (C.AfterRename.fusion terms {υ = λ x → lift terms σ (together x)} (λ _ → refl) t)
    where
    point : ∀ {A} (x : Var (More (More Γ)) A) →
            walk names together (lift terms (lift terms σ) x) ≡ lift terms σ (together x)
    point here = refl
    point (there x) =
      C.AfterRename.fusion names {υ = λ y → y} (λ _ → refl) (lift terms σ x) ∙ renameId (lift terms σ x)

open R.Level

-- Retain a joint bound unless at least one variable drops out.
private
  drops : R.Level (More Γ) → R.Level (More Γ) → Bool
  drops (finite _) _ = true
  drops _ (finite _) = true
  drops _ _ = false

  unused : Table Γ → Bool
  unused t = drops (R.level t) (R.level (transpose t))

  one : ∀ (a : R.Level (More Γ)) k → drops a (finite k) ≡ true
  one (finite _) _ = refl
  one omega _ = refl
  one (supNat _) _ = refl

  keep : (σ : Map Term Γ Δ) (a b : R.Level (More Γ)) → drops a b ≡ true →
         drops (R.replay (lift terms σ) a) (R.replay (lift terms σ) b) ≡ true
  keep σ (finite _) _ _ = refl
  keep σ omega (finite _) _ = refl
  keep σ (supNat u) (finite k) _ =
    one (R.replay (lift terms σ) (supNat u)) (nf (R.assign σ k))

  survives : (σ : Map Term Γ Δ) (t : Table Γ) → unused t ≡ true → unused (assign σ t) ≡ true
  survives σ t p rewrite transposeAssign σ t | R.again (lift terms σ) t | R.again (lift terms σ) (transpose t) =
    keep σ (R.level t) (R.level (transpose t)) p

data Bound (Γ : Context) : Set where
  single : R.Level Γ → Bound Γ
  joint : Table Γ → Bound Γ

-- When one variable is unused, the diagonal contains every remaining input.
private
  select : Bool → Table Γ → Bound Γ
  select true t = single (R.level (diagonal t))
  select false t = joint (nf t)

bound : Table Γ → Bound Γ
bound t = select (unused t) t

stable : ∀ {t u : Table Γ} → t ≈ u → bound t ≡ bound u
stable {t = t} {u} p rewrite R.stable p | R.stable (renameEq swap p) = check (unused u)
  where
  check : ∀ b → select b t ≡ select b u
  check true = cong single (R.stable (renameEq together p))
  check false = cong joint (nfEq p)

replay : Map Term Γ Δ → Bound Γ → Bound Δ
replay σ (single l) = single (R.replay σ l)
replay σ (joint u) = bound (assign σ u)

again : (σ : Map Term Γ Δ) (t : Table Γ) → bound (assign σ t) ≡ replay σ (bound t)
again σ t with unused t in found
... | true rewrite survives σ t found | diagonalAssign σ t | R.again σ (diagonal t) = refl
... | false with normalize t
...   | result v p = stable (R.transport (lift terms σ) p)

private
  sameInput : (t : Table Γ) → diagonal (transpose t) ≡ diagonal t
  sameInput {Γ} t = C.AfterRename.fusion names {υ = together} point t
    where
    point : ∀ {A} (x : Var (More (More Γ)) A) → together (swap x) ≡ together x
    point here = refl
    point (there here) = refl
    point (there (there x)) = refl

  diagonalDrop : (k : R.Index Γ) → diagonal (R.raise k) ≡ k
  diagonalDrop k = C.AfterRename.fusion names {υ = λ x → x} (λ _ → refl) k ∙ renameId k

-- The diagonal is used only with a conversion that removes one of the two binders.
data Omission {Γ} (t : Table Γ) : Set where
  noColumn : ∀ k → t ≈ R.raise k → Omission t
  noRow : ∀ k → transpose t ≈ R.raise k → Omission t

omission : (t : Table Γ) → unused t ≡ true → Omission t
omission t with R.level t | R.read t | R.level (transpose t) | R.read (transpose t)
... | _ | R.constant k p | _ | _ = λ _ → noColumn k p
... | _ | _ | _ | R.constant k p = λ _ → noRow k p
... | omega | _ | omega | _ = λ ()
... | omega | _ | supNat _ | _ = λ ()
... | supNat _ | _ | omega | _ = λ ()
... | supNat _ | _ | supNat _ | _ = λ ()

-- Agreement with the unary rule for either surviving argument.
rows : ∀ {t : Table Γ} (k : R.Index Γ) → t ≈ R.raise k → bound t ≡ single (R.level k)
rows {t = t} k p rewrite R.independent k p =
  cong single (R.stable (chain (renameEq together p) (fromEq (diagonalDrop k))))

columns : ∀ {t : Table Γ} (k : R.Index Γ) → transpose t ≈ R.raise k → bound t ≡ single (R.level k)
columns {t = t} k p rewrite R.independent k p | one (R.level t) (nf k) =
  cong single (R.stable (chain (fromEq (sym (sameInput t)))
                          (chain (renameEq together p) (fromEq (diagonalDrop k)))))

-- A row computed as ω is a column expression independent of the row.
private
  column : ∀ {t : Table Γ} → R.Rising t → transpose t ≡ R.raise (diagonal t)
  column R.start = refl
  column (R.more r) = cong s (column r)

  rises : ∀ {t : Table Γ} → R.Rising t → R.level (diagonal t) ≡ omega
  rises R.start = refl
  rises (R.more {t} r) = R.inside (diagonal t) ∙ cong R.step (rises r)

unbounded : ∀ {t : Table Γ} → R.Reading t omega → bound t ≡ single omega
unbounded (R.grows {u} r p) =
  stable p ∙ (columns {t = u} (diagonal u) (fromEq (column r)) ∙ cong single (rises r))

-- Partial application specializes the level of the row, never the whole bound.
row : Term Γ nat → Table Γ → R.Level Γ
row i t = R.replay (C.cons i var) (R.level t)

freshRow : (i : Term Γ nat) (t : Table Γ) →
           R.level (R.assign (C.cons i var) t) ≡ row i t
freshRow i t = R.again (C.cons i var) t

module Examples where
  i : Table Γ
  i = var (there here)
  j : Table Γ
  j = var here

  F = extend empty (nat ⇒ nat ⇒ nat)
  source : Table F
  source = s (app (app (var (there (there here))) i) j)

  both : bound source ≡ joint source
  both = refl

  use : Table Γ → Bound Γ
  use t = replay (C.cons (lam (lam t)) (λ ())) (bound source)

  constant : use {empty} (C.numeral 7) ≡ single (finite (C.numeral 8))
  constant = refl

  left : use {empty} i ≡ single omega
  left = refl

  right : use {empty} j ≡ single omega
  right = refl

  third : row (C.numeral 3) (s (i {empty})) ≡ finite (C.numeral 4)
  third = refl

  atEveryRow : row (C.numeral 3) (s (j {empty})) ≡ omega
  atEveryRow = refl

  slow : use {empty} (R.slowZero i) ≡ single (supNat R.slow)
  slow = refl

  -- f 0 j = 0, f (S k) j = j.
  mixed : Table empty
  mixed = recN z (lam (lam (var (there (there here))))) i

  retained : use mixed ≡ joint (s mixed)
  retained = refl

  first : row z (s mixed) ≡ finite (s z)
  first = refl

  second : row (s z) (s mixed) ≡ omega
  second = refl

  -- Equal inputs miss every large entry of the first row.
  sparse : Table empty
  sparse = s (recN j (lam (lam z)) i)

  diagonalOne : ∀ n → R.value (diagonal sparse) n ≡ 1
  diagonalOne zero = refl
  diagonalOne (suc n) = refl

  rowZero : ∀ n → C.interpret sparse (C.put n (C.put 0 C.emptyD)) ≡ suc n
  rowZero n = refl

  keepBoth : bound sparse ≡ joint sparse
  keepBoth = refl

  H = extend empty (nat ⇒ nat)
  hj : Table H
  hj = app (var (there (there here))) j

  col : R.Index H
  col = s (app (var (there here)) (var here))

  oneColumn : use hj ≡ single (supNat col)
  oneColumn = refl

  -- An outer choice n decides which of the selectors survives.
  choice : Table (More H)
  choice = s (recN (app (var (there (there (there here)))) j)
                   (lam (lam (var (there (there (there here)))))) (var (there (there here))))

  choose : Term H nat → Bound H
  choose n = replay (C.cons n var) (bound choice)

  pending : bound choice ≡ joint choice
  pending = refl

  takeColumn : choose z ≡ single (supNat col)
  takeColumn = refl

  later : replay (C.cons (lam (C.numeral 7)) (λ ())) (choose z) ≡
          single {empty} (finite (C.numeral 8))
  later = refl

  takeRow : choose (s z) ≡ single omega
  takeRow = refl
