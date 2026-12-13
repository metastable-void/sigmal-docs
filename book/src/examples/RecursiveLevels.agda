{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecursiveLevels where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import FunctionTerms using (_≡_; refl; cong; sym; _∙_)
open import NaturalNormalForms using (Context; empty; extend; nat; _⇒_; here; there; Normal)
open import NaturalEvaluation using (Term; var; lam; app; bind; z; s; recN)
open import NaturalConversion using (_≈_; chain; flip; numeral; instantiate; walk; names; terms;
  Map; lift; fromEq)
import NaturalConversion as C
import NaturalNormalForms as N
open import OpenNaturalConversion using (readNormal; unique; normalize; result; renameEq; parameter;
  stuckFunction; identity; sameTerm; readRenN; renameN; readNeutral)
import LevelModel as L
open import FunctionChecking using (yes; no; incomplete)
open import FunctionConversion using (meet; Empty)
open import FunctionNormalization using (absurd)
import NaturalConfluence as P

private variable
  Γ Δ : Context

-- The input includes the successor when the codomain is a universe.
Index : Context → Set
Index Γ = Term (extend Γ nat) nat

data Level (Γ : Context) : Set where
  finite : Term Γ nat → Level Γ
  omega : Level Γ
  supNat : Index Γ → Level Γ

raise : Term Γ nat → Index Γ
raise = walk names there

drop : ∀ (k x : Term Γ nat) → instantiate (raise k) x ≡ k
drop k x = C.AfterRename.fusion terms {υ = var} (λ _ → refl) k ∙ C.identitySub (λ _ → refl) k

-- Test independence by reconstructing the entire open body from a candidate.
private
  test : Index Γ → Level Γ
  test t with sameTerm (raise (instantiate t z)) t
  ... | yes _ = finite (instantiate t z)
  ... | no _ = supNat t
  ... | incomplete ()

  fixed : (k : Term Γ nat) → test (raise k) ≡ finite k
  fixed k with sameTerm (raise (instantiate (raise k) z)) (raise k)
  ... | yes _ = cong finite (drop k z)
  ... | no p = absurd (p (cong raise (drop k z)))
  ... | incomplete ()

step : Level Γ → Level Γ
step (finite k) = finite (s k)
step omega = omega
step (supNat t) = supNat (s t)

private
  scan : Index Γ → Level Γ
  scan (s t) = step (scan t)
  scan (var here) = omega
  scan t = test t

  outer : (k : Term Γ nat) → scan (raise k) ≡ finite k
  outer (s k) = cong step (outer k)
  outer z = refl
  outer (var x) = fixed (var x)
  outer (app f x) = fixed (app f x)
  outer (bind a b) = fixed (bind a b)
  outer (recN a b n) = fixed (recN a b n)

level : Index Γ → Level Γ
level t with normalize t
... | result v _ = scan (readNormal v)

normal : ∀ {t : Index Γ} (v : Normal (extend Γ nat) nat) →
         t ≈ readNormal v → level t ≡ scan (readNormal v)
normal {t = t} v p with normalize t
... | result w q = cong scan (unique w v (chain (flip q) p))

stable : ∀ {t u : Index Γ} → t ≈ u → level t ≡ level u
stable {u = u} p with normalize u
... | result v q = normal v (chain p q)

inside : ∀ (t : Index Γ) → level (s t) ≡ step (level t)
inside t with normalize t
... | result v p = normal (N.succ v) (C.succC p)

nf : Term Γ nat → Term Γ nat
nf t with normalize t
... | result v _ = readNormal v

-- Completeness for independent terms, including a neutral outer application.
independent : ∀ {t} (k : Term Γ nat) → t ≈ raise k → level t ≡ finite (nf k)
independent k p with normalize k
... | result v q =
  let shift = readRenN there v
  in normal (renameN there v) (chain p (chain (renameEq there q) (fromEq shift))) ∙
     (cong scan (sym shift) ∙ outer (readNormal v))

assign : Map Term Γ Δ → Index Γ → Index Δ
assign σ = walk terms (lift terms σ)

transport : (σ : Map Term Γ Δ) {t u : Index Γ} → t ≈ u → assign σ t ≈ assign σ u
transport σ eq with P.common eq
... | meet v l r = P.fromCommon (meet (assign σ v) (send l) (send r))
  where
  send : ∀ {t u} → P.Steps t u → P.Steps (assign σ t) (assign σ u)
  send = P.under (assign σ) (P.subStep (λ x → P.stay (lift terms σ x)))

data Rising {Γ : Context} : Index Γ → Set where
  start : Rising (var here)
  more : ∀ {t} → Rising t → Rising (s t)

-- Expose the conversion that justifies each result to the consumer.
data Reading {Γ} (t : Index Γ) : Level Γ → Set where
  constant : ∀ k → t ≈ raise k → Reading t (finite k)
  grows : ∀ {u} → Rising u → t ≈ u → Reading t omega
  retained : ∀ u → t ≈ u → Reading t (supNat u)

private
  tested : ∀ (t : Index Γ) → Reading t (test t)
  tested t with sameTerm (raise (instantiate t z)) t
  ... | yes p = constant _ (fromEq (sym p))
  ... | no _ = retained t C.same
  ... | incomplete ()

  up : ∀ {t : Index Γ} {l} → Reading t l → Reading (s t) (step l)
  up (constant k p) = constant (s k) (C.succC p)
  up (grows r p) = grows (more r) (C.succC p)
  up (retained u p) = retained (s u) (C.succC p)

  shape : ∀ (t : Index Γ) → Reading t (scan t)
  shape z = constant z C.same
  shape (s t) = up (shape t)
  shape (var here) = grows start C.same
  shape t@(var (there _)) = tested t
  shape t@(app _ _) = tested t
  shape t@(bind _ _) = tested t
  shape t@(recN _ _ _) = tested t

read : (t : Index Γ) → Reading t (level t)
read t with normalize t
... | result v p = explain (shape (readNormal v))
  where
  explain : ∀ {l} → Reading (readNormal v) l → Reading t l
  explain (constant k eq) = constant k (chain p eq)
  explain (grows r eq) = grows r (chain p eq)
  explain (retained u eq) = retained u (chain p eq)

-- Reuse the finite or omega result, or rerun the retained body after assignment.
replay : Map Term Γ Δ → Level Γ → Level Δ
replay σ (finite k) = finite (nf (walk terms σ k))
replay σ omega = omega
replay σ (supNat t) = level (assign σ t)

growing : (σ : Map Term Γ Δ) {u : Index Γ} → Rising u → level (assign σ u) ≡ omega
growing σ start = refl
growing σ (more {t = u} r) = inside (assign σ u) ∙ cong step (growing σ r)

again : (σ : Map Term Γ Δ) (t : Index Γ) → level (assign σ t) ≡ replay σ (level t)
again σ t with level t | read t
... | _ | constant k eq =
  independent (walk terms σ k) (chain (transport σ eq) (fromEq (C.shiftSub σ k)))
... | _ | grows r eq = stable (transport σ eq) ∙ growing σ r
... | _ | retained u eq = stable (transport σ eq)

value : Index empty → Nat → Nat
value t n = C.interpret t (C.put n C.emptyD)

-- Relate pointwise interpretation to the closed evaluator after substitution.
specialize : ∀ t n → value t n ≡ C.answer (instantiate t (numeral n))
specialize t n = cong (value t) (sym (C.numeralD n)) ∙
  (C.sound {ρ = C.emptyD} {θ = C.emptyD}
    (chain (C.beta t (numeral n)) (C.convertsToAnswer _)) (λ ()) ∙ C.numeralD _)

-- Check the least bound under every closing assignment to the outer parameters.
Correct : Map Term Γ empty → Index Γ → Level Γ → Set
Correct σ t (finite k) = L.Supremum (value (assign σ t)) (L.fin (C.answer (walk terms σ k)))
Correct σ t omega = L.Supremum (value (assign σ t)) (L.omega+ 0)
Correct σ t (supNat u) = t ≈ u

same : (σ : Map Term Γ empty) {t u : Index Γ} → t ≈ u →
       ∀ n → value (assign σ t) n ≡ value (assign σ u) n
same σ eq n = C.sound {ρ = C.put n C.emptyD} {θ = C.put n C.emptyD} (transport σ eq)
                       λ { here → refl ; (there ()) }

correct : (σ : Map Term Γ empty) (t : Index Γ) → Correct σ t (level t)
correct σ t with level t | read t
... | _ | constant k eq = L.constantAt point
  where
  point : ∀ n → value (assign σ t) n ≡ C.answer (walk terms σ k)
  point n rewrite same σ eq n | C.shiftSub {B = nat} σ k =
    specialize (raise (walk terms σ k)) n ∙ cong C.answer (drop (walk terms σ k) (numeral n))
... | _ | grows r eq = L.cofinal (λ n → n) point
  where
  reaches : ∀ {u} → Rising u → ∀ n → n L.≤ value (assign σ u) n
  reaches start = L.≤-refl
  reaches (more p) n = L.weaken (reaches p n)

  point : ∀ n → n L.≤ value (assign σ t) n
  point n rewrite same σ eq n = reaches r n
... | _ | retained u eq = eq

import UniverseBounds as U
open U.JointBounds using (gap)

-- The same symbolic verdict covers two different mathematical bounds.
slowZero : Index Γ → Index Γ
slowZero = recN z (lam (lam (var here)))

slow : Index empty
slow = s (slowZero parameter)

slowStays : level slow ≡ supNat slow
slowStays = refl

slowAtZero : level (s (slowZero {empty} z)) ≡ finite (s z)
slowAtZero = refl

slowLeast : L.Supremum (value slow) (L.fin 1)
slowLeast = L.constantAt allOne
  where
  allOne : ∀ n → value slow n ≡ 1
  allOne zero = refl
  allOne (suc n) = allOne n

-- Subtract m by applying predecessor m times to the bound n.
minus : Nat → N.Neutral (extend empty nat) nat
minus zero = N.var here
minus (suc m) = N.elim N.zero (N.lambda (N.lambda (N.neutral (N.var (there here))))) (minus m)

body : Nat → Index empty
body m = s (readNormal (N.neutral (minus m)))

noCut : level (body 0) ≡ omega
noCut = refl

differs : ∀ m → let t = readNeutral (minus m) in raise (instantiate t z) ≡ t → Empty
differs zero ()
differs (suc m) eq = differs m (cong argument eq)
  where
  argument : Index empty → Index empty
  argument (recN _ _ t) = t
  argument _ = z

kept : ∀ (t : Index Γ) → (raise (instantiate t z) ≡ t → Empty) → test t ≡ supNat t
kept t apart with sameTerm (raise (instantiate t z)) t
... | yes eq = absurd (apart eq)
... | no _ = refl
... | incomplete ()

cutStays : ∀ m → level (body (suc m)) ≡ supNat (body (suc m))
cutStays m = normal (N.succ (N.neutral (minus (suc m)))) C.same ∙
             cong step (kept (readNeutral (minus (suc m))) (differs (suc m)))

pred : Nat → Nat
pred = C.foldN 0 (λ k _ → k)

shift : ∀ m n → pred (gap m n) ≡ gap (suc m) n
shift zero zero = refl
shift (suc m) zero = refl
shift zero (suc n) = refl
shift (suc m) (suc n) = shift m n

compute : ∀ m n → value (readNormal (N.neutral (minus m))) n ≡ gap m n
compute zero n = refl
compute (suc m) n = cong pred (compute m n) ∙ shift m n

through : ∀ m n → n U.≤ m → value (body m) n ≡ 1
through m n p = cong suc (compute m n ∙ U.ProductClient.agrees-through m n p)

cutLeast : ∀ m → L.Supremum (value (body m)) (L.omega+ 0)
cutLeast m = L.cofinal (λ k → m + k) reaches
  where
  at : ∀ c k → gap c (c + k) ≡ k
  at zero k = refl
  at (suc c) k = at c k

  reaches : ∀ k → k L.≤ value (body m) (m + k)
  reaches k rewrite compute m (m + k) | at m k = L.weaken (L.≤-refl k)

stuck : level (s (app stuckFunction parameter)) ≡ supNat (s (app stuckFunction parameter))
stuck = refl

applied : level (s (app (recN identity (lam (lam (var here))) (s z)) parameter)) ≡ omega
applied = refl

module Import where
  Inputs = extend empty (nat ⇒ nat)

  -- Producer checks S (F n) with F in the outer context.
  source : Index Inputs
  source = s (app (var (there here)) (var here))

  unresolved : level source ≡ supNat source
  unresolved = refl

  use : Term Δ (nat ⇒ nat) → Level Δ
  use f = replay (C.cons f (λ ())) (level source)

  zeroFunction : use {empty} (lam z) ≡ finite (s z)
  zeroFunction = refl

  forwards : use {empty} identity ≡ omega
  forwards = refl

  recursive : use {empty} (lam (slowZero parameter)) ≡ supNat slow
  recursive = refl

  predecessor : use {empty} (lam (recN z (lam (lam (var (there here)))) parameter)) ≡
                supNat (body 1)
  predecessor = refl

  -- The caller's k stays outside n, even if both are printed with the same name.
  capture : use {extend empty nat} (lam (var (there here))) ≡ finite (s (var here))
  capture = refl

  neutral : use {extend Inputs nat} (lam (app (var (there (there here))) (var (there here)))) ≡
            finite (s (app (var (there here)) (var here)))
  neutral = refl

  -- Erasing n can expose a neutral outer result.
  erased : level {Inputs} (app (lam (app (var (there (there here))) z)) (var here)) ≡
           finite (app (var here) z)
  erased = refl

  -- The scrutinee k is independent of n, but the zero branch uses n.
  plus : Index (extend empty nat)
  plus = recN (var here) (lam (lam (s (var here)))) (var (there here))

  underBranch : level plus ≡ supNat plus
  underBranch = refl

  atOne : replay (C.cons (s z) (λ ())) (level plus) ≡ omega {empty}
  atOne = refl
