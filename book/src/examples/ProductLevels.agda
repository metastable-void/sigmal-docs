{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ProductLevels where

open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Maybe using (just; nothing)
open import FunctionTerms
open import FunctionConversion using (U; Empty; equal; Both; both; One; inside; here; later)
open import LocalDefinitions using (In; raw; expand; expandShift; assume; dropRaised)
open import FunctionTyping using (Context; param; local; env; Assigns; underP)
open import FunctionChecking using (Decide; yes; no)
open import FunctionNormalization using (absurd; termEq; Finished; finished)
open import FamilyConstructors using (Result; ready; invalid; unfinished; _>>=_)
open import ConstructorScope using (Preimage; remove; smaller; round-trip)
open import InferenceScope using (weakenFinished; shiftEquation)
open import UniformFieldLevels using (normal; completed; sameImage; weaken; tooHigh; standard)
open import HeaderBindings using (build)
import LevelModel as L

-- The binder is nearest. The rigid successor sits at i before the binder.
data Rising (i : Nat) : Term → Set where
  bound : Rising i (var 0)
  up : ∀ {t} → Rising i t → Rising i (App (var (suc i)) t)

rising : ∀ i t → Decide (Rising i t)
rising i (var zero) = yes bound
rising i (var (suc _)) = no (λ ())
rising i (U _) = no (λ ())
rising i (node (constant _) end) = no (λ ())
rising i (Pi _ _) = no (λ ())
rising i (Lam _ _ _) = no (λ ())
rising i (Let _ _ _) = no (λ ())
rising i (App f t) with termEq f (var (suc i)) | rising i t
... | no different | _ = no λ { (up _) → different refl }
... | _ | no other = no λ { (up p) → other p }
... | yes refl | yes p = yes (up p)

argument : ∀ {f g a b} → App f a ≡ App g b → a ≡ b
argument refl = refl

usesBinder : ∀ {i t} → Rising i t → Preimage 0 t → Empty
usesBinder bound (var _ , ())
usesBinder (up p) (App f t , eq) = usesBinder p (t , argument eq)

data Level : Set where
  finite : Term → Level
  omega : Level
  supNat : Term → Level

-- Classify the normalized body level, including the successor for a universe.
classify : Nat → Term → Level
classify i t with smaller 0 t
... | just k = finite k
... | nothing with rising i t
...   | yes _ = omega
...   | no _ = supNat t

-- Invert a reported level. A retained binder has neither reducible shape.
data Reading (i : Nat) (t : Term) : Level → Set where
  independent : ∀ k → ren suc k ≡ t → Reading i t (finite k)
  unbounded : Rising i t → Reading i t omega
  neutral : (Preimage 0 t → Empty) → (Rising i t → Empty) → Reading i t (supNat t)

reading : ∀ i t → Reading i t (classify i t)
reading i t with remove 0 t
... | yes (k , eq) = independent k eq
... | no stays with rising i t
...   | yes p = unbounded p
...   | no other = neutral stays other

explain : ∀ i t {k} → classify i t ≡ k → Reading i t k
explain i t refl = reading i t

fixed : ∀ i k → classify i (ren suc k) ≡ finite k
fixed i k rewrite round-trip 0 k = refl

growing : ∀ {i t} → Rising i t → classify i t ≡ omega
growing {i} {t} p with remove 0 t
... | yes occurs = absurd (usesBinder p occurs)
... | no _ with rising i t
...   | no reject = absurd (reject p)
...   | yes _ = refl

-- In the finite row, any interpretation of the outer term is constant in n.
fixedLeast : ∀ i t k → classify i t ≡ finite k → (interpret : Term → Nat) →
             Both (∀ x → t [ x ] ≡ k) (L.Supremum (λ _ → interpret k) (L.fin (interpret k)))
fixedLeast i t k eq interpret with explain i t eq
... | independent .k refl = both (λ x → dropRaised x k) (L.constant (interpret k))

meaning : ∀ {i t} → Rising i t → Nat → Nat
meaning bound n = n
meaning (up p) n = suc (meaning p n)

atLeast : ∀ {i t} (p : Rising i t) n → n L.≤ meaning p n
atLeast bound n = L.≤-refl n
atLeast (up p) n = weaken (atLeast p n)

risingLeast : ∀ {i t} (p : Rising i t) → L.Supremum (meaning p) (L.omega+ 0)
risingLeast p = L.supremum (λ _ → L.fin-omega) least
  where
    least : ∀ b → L.Bound (meaning p) b → L.omega+ 0 L.⊑ b
    least (L.omega+ _) _ = L.omega-omega L.z≤
    least (L.fin k) cover with cover (suc k)
    ... | L.fin-fin q = absurd (tooHigh (L.≤-trans (atLeast p (suc k)) q) refl)

-- Starting with numeral n gives exactly the chain whose length we interpret.
atNumeral : ∀ {i t} (p : Rising i t) z n →
            t [ build z (var i) n ] ≡ build z (var i) (meaning p n)
atNumeral bound z n = refl
atNumeral {i} (up p) z n = cong (App (var i)) (atNumeral p z n)

omegaLeast : ∀ i t → classify i t ≡ omega →
             Σ (Nat → Nat) (λ f → Both (∀ z n → t [ build z (var i) n ] ≡ build z (var i) (f n))
                                      (L.Supremum f (L.omega+ 0)))
omegaLeast i t eq with explain i t eq
... | unbounded p = meaning p , both (atNumeral p) (risingLeast p)

-- A checked assignment sends successor to successor. The new n stays nearest.
mapped : ∀ {σ i j t} → σ i ≡ var j → Rising i t →
         Rising j (sub (liftS inner σ) t)
mapped eq bound = bound
mapped eq (up p) rewrite eq = up (mapped eq p)

rigid : ∀ {Γ i t} → expand Γ i ≡ var i → Rising i t → Finished (assume Γ) t
rigid e bound = finished (λ ()) refl
rigid {Γ} {i} {App _ t} e (up p) = finished stuck
  (cong₂ App (cong (ren suc) e) (Finished.expandedAlready (rigid {Γ} e p)))
  where
    stuck : ∀ {u} → One (App (var (suc i)) t) u → Empty
    stuck (inside (here ()))
    stuck (inside (later (here step))) = Finished.normal (rigid {Γ} e p) step

-- The incoming assignment is for the outer declarations. Extend it under n.
module Import {Γ Δ σ} (m : Assigns Γ Δ σ) (N : Term) (j : Nat) where
  source = param Γ N
  target = param Δ (sub σ N)
  τ = liftS inner σ
  T = ren suc N
  T′ = sub τ T

  -- A constant under n can still contain a computation in the outer context.
  finiteAgain : ∀ a b c i t k v u w →
    normal a source T t ≡ ready v → classify i v ≡ finite k →
    normal b target T′ (sub τ t) ≡ ready u →
    normal c Δ (sub σ N) (sub σ k) ≡ ready w →
    classify j u ≡ finite w
  finiteAgain a b c i t k v u w first claim second third
    with explain i v claim | completed c Δ (sub σ N) (sub σ k) third
  ... | independent .k refl | both _ (both eq nf) = cong (classify j) same ∙ fixed j w
    where
      lifted : In (env target) (sub τ (ren suc k)) (ren suc w)
      lifted rewrite expandShift σ τ (λ _ → refl) k = shiftEquation eq

      same : u ≡ ren suc w
      same = sameImage {T = T} {t} a b (underP N m) first second lifted (weakenFinished nf)

  omegaAgain : ∀ a b i t v u → σ i ≡ var j → expand (env Δ) j ≡ var j → classify i v ≡ omega →
    normal a source T t ≡ ready v →
    normal b target T′ (sub τ t) ≡ ready u →
    classify j u ≡ omega
  omegaAgain a b i t v u keeps stays claim first second with explain i v claim
  ... | unbounded p = cong (classify j) same ∙ growing shape
    where
      shape = mapped {σ} keeps p

      same : u ≡ sub τ v
      same = sameImage {T = T} {t} a b (underP N m) first second
                       (raw equal) (rigid {env Δ} stays shape)

  -- For a symbolic level substitute under the binder and run classification again.
  rerun : ∀ a b c t v u w →
    normal a source T t ≡ ready v →
    normal b target T′ (sub τ t) ≡ ready u →
    normal c target T′ (sub τ v) ≡ ready w →
    classify j u ≡ classify j w
  rerun a b c t v u w first second third with completed c target T′ (sub τ v) third
  ... | both _ (both eq nf) = cong (classify j)
    (sameImage {T = T} {t} a b (underP N m) first second eq nf)

-- The two checks use the same resolved imports. Only the application
-- substitutes the particular argument. All levels here are normalized.
module Example where
  open import Agda.Builtin.Bool using (Bool; true; false)
  import InterfaceSubstitution as I

  -- N, Z, S, F and H, oldest first. The first three slots never change.
  N = var 4
  Z = var 3
  S = var 2
  F = var 1
  H = var 0
  one = App S Z
  arrow : Nat → Term
  arrow i = Pi (var i) (var (suc i))
  unknown = param standard (arrow 2)
  identity = local standard (arrow 2) (Lam (var 2) (var 3) (var 0))
  constantZero = local standard (arrow 2) (Lam (var 2) (var 3) (var 2))
  withZero withS : Context → Context
  withZero Γ = local Γ (arrow 3) (Lam (var 3) (var 4) (var 3))
  withS Γ = local Γ (arrow 3) (var 1)
  alias = local unknown (arrow 3) (var 0)
  distinct = param unknown (arrow 3)

  body : Term → Term
  body f = App (var 3) (App (ren suc f) (var 0))

  level : Nat → Context → Term → Result Level
  level fuel Γ f = normal fuel (param Γ N) (var 5) (body f) >>= λ nf → ready (classify 2 nf)

  equalTerm : Term → Term → Bool
  equalTerm t u with termEq t u
  ... | yes _ = true
  ... | no _ = false

  agrees : Level → Level → Bool
  agrees omega omega = true
  agrees (finite x) (finite y) = equalTerm x y
  agrees (supNat x) (supNat y) = equalTerm x y
  agrees _ _ = false

  call : Nat → Context → Term → Result Bool
  call fuel Γ a =
    normal fuel Γ N (App F a) >>= λ x →
    normal fuel Γ N (App H a) >>= λ y →
    ready (equalTerm x y)

  -- The product levels can agree while the call fails, and conversely.
  record Row : Set where
    constructor row
    field
      producer : Level
      sameLevel atArgument : Bool

  check : Nat → Context → Term → Result Row
  check fuel Γ a =
    level fuel Γ F >>= λ p →
    level fuel Γ H >>= λ q →
    call fuel Γ a >>= λ ok → ready (row p (agrees p q) ok)

  through-alias : check 3 alias Z ≡ ready (row (supNat (body F)) true true)
  through-alias = refl

  two-assumptions : check 3 distinct Z ≡ ready (row (supNat (body F)) false false)
  two-assumptions = refl

  shared-zero : check 3 (withZero identity) Z ≡ ready (row omega false true)
  shared-zero = refl

  separates-at-one : check 3 (withZero identity) one ≡ ready (row omega false false)
  separates-at-one = refl

  same-bound : check 3 (withS identity) Z ≡ ready (row omega true false)
  same-bound = refl

  constant-product : check 3 (withS constantZero) Z ≡ ready (row (finite one) false false)
  constant-product = refl

  both-zero : check 3 (withZero constantZero) Z ≡ ready (row (finite one) true true)
  both-zero = refl

  -- These are permitted specializations of the two opaque arguments.
  slots = H ∷ F ∷ S ∷ Z ∷ N ∷ []
  as-constants : I.verdict (I.assignment 3 distinct (withZero constantZero) slots) ≡ I.passes
  as-constants = refl

  as-functions : I.verdict (I.assignment 3 distinct (withS identity) slots) ≡ I.passes
  as-functions = refl

  -- The old constant body is an obligation if F was transparent.
  changed : I.verdict (I.assignment 3 (withZero constantZero) (withZero identity) slots) ≡ I.fails
  changed = refl

  -- The extra binder in the type must not capture a caller's k.
  outerIndex = local (param standard (var 2)) (arrow 3) (Lam (var 3) (var 4) (var 1))
  not-captured : level 2 outerIndex H ≡ ready (finite (App S (var 1)))
  not-captured = refl

  budget : level 1 (withZero identity) F ≡ unfinished
  budget = refl

  successor : level 3 distinct S ≡ ready omega
  successor = refl

  constantOne = local unknown (arrow 3) (Lam (var 3) (var 4) (App (var 2) (var 3)))
  two : level 2 constantOne H ≡ ready (finite (App S one))
  two = refl

  neutral-at-zero-budget : level 0 distinct F ≡ ready (supNat (body F))
  neutral-at-zero-budget = refl

  -- This function returns zero but takes a type. Its use at n must fail.
  ignoresType = Lam (U 0) (var 5) (var 4)
  invalid-input : level 3 distinct ignoresType ≡ invalid
  invalid-input = refl
