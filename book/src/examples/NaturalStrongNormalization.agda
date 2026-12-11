{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module NaturalStrongNormalization where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import FunctionTerms using (_≡_; refl; cong)
open import WellFounded using (_≤_; _<_; z≤; s≤; reflexive; transitive; Acc; intro; accessible)
open import FunctionTyping using (maxN)
open import ReplayBudget using (leftBound; rightBound)
open import ByteRanges using (leastMax; pastItself)
open import NaturalNormalForms using (Context; Type; nat; _⇒_; Var; empty; extend; here; there)
open import NaturalEvaluation using (Term; var; z; s; lam; app; bind; recN)
open import NaturalConversion using (Map; walk; lift; cons; names; terms; instantiate)

private variable
  Γ Δ : Context
  A B : Type

next : ∀ n → n ≤ suc n
next zero = z≤
next (suc n) = s≤ (next n)

summand : ∀ k n → n ≤ (k + n)
summand zero n = reflexive n
summand (suc k) n = transitive (summand k n) (next _)

addMono : ∀ {k j m n} → k ≤ j → m ≤ n → (k + m) ≤ (j + n)
addMono {j = j} z≤ q = transitive q (summand j _)
addMono (s≤ p) q = s≤ (addMono p q)

addStrictValue : ∀ k {m n} → m < n → (k + m) < (k + n)
addStrictValue zero p = p
addStrictValue (suc k) p = s≤ (addStrictValue k p)

maxMono : ∀ {x x′ y y′} → x ≤ x′ → y ≤ y′ → maxN x y ≤ maxN x′ y′
maxMono p q = leastMax (transitive p (leftBound _ _)) (transitive q (rightBound _ _))

-- Each simple type carries both a weak order and a strict order observable at Nat.
record Domain : Set₁ where
  field
    V : Set
    Le Lt : V → V → Set
    id≤ : ∀ x → Le x x
    compose : ∀ {x y z} → Le x y → Le y z → Le x z
    before : ∀ {x y z} → Le x y → Lt y z → Lt x z
    after : ∀ {x y z} → Lt x y → Le y z → Lt x z
    relax : ∀ {x y} → Lt x y → Le x y
    point : V
    rank : V → Nat
    rank≤ : ∀ {x y} → Le x y → rank x ≤ rank y
    rank< : ∀ {x y} → Lt x y → rank x < rank y
    raise : Nat → V → V
    raise≤ : ∀ {k j x y} → k ≤ j → Le x y → Le (raise k x) (raise j y)
    count< : ∀ {k j x y} → k < j → Le x y → Lt (raise k x) (raise j y)
    value< : ∀ k {x y} → Lt x y → Lt (raise k x) (raise k y)
    grows : ∀ k x → Lt x (raise (suc k) x)
    join : V → V → V
    left≤ : ∀ x y → Le x (join x y)
    right≤ : ∀ x y → Le y (join x y)
    join≤ : ∀ {a b c d} → Le a c → Le b d → Le (join a b) (join c d)
    join< : ∀ {a b c d} → Lt a c → Lt b d → Lt (join a b) (join c d)
open Domain

numbers : Domain
V numbers = Nat
Le numbers = _≤_
Lt numbers = _<_
id≤ numbers = reflexive
compose numbers = transitive
before numbers p q = transitive (s≤ p) q
after numbers = transitive
relax numbers p = transitive (next _) p
point numbers = zero
rank numbers n = n
rank≤ numbers p = p
rank< numbers p = p
raise numbers = _+_
raise≤ numbers = addMono
count< numbers {k} p q = addMono {k = suc k} p q
value< numbers = addStrictValue
grows numbers k n = s≤ (summand k n)
join numbers = maxN
left≤ numbers = leftBound
right≤ numbers = rightBound
join≤ numbers = maxMono
join< numbers {a} {b} p q = maxMono {x = suc a} {y = suc b} p q

record Monotone (X Y : Domain) : Set where
  constructor fun
  field
    run : V X → V Y
    mono : ∀ {x y} → Le X x y → Le Y (run x) (run y)
open Monotone

-- The two function orders compare at every argument, including at function-valued ones.
arrows : Domain → Domain → Domain
V (arrows X Y) = Monotone X Y
Le (arrows X Y) f g = ∀ x → Le Y (run f x) (run g x)
Lt (arrows X Y) f g = ∀ x → Lt Y (run f x) (run g x)
id≤ (arrows X Y) f x = id≤ Y (run f x)
compose (arrows X Y) p q x = compose Y (p x) (q x)
before (arrows X Y) p q x = before Y (p x) (q x)
after (arrows X Y) p q x = after Y (p x) (q x)
relax (arrows X Y) p x = relax Y (p x)
point (arrows X Y) = fun (λ _ → point Y) (λ _ → id≤ Y (point Y))
rank (arrows X Y) f = rank Y (run f (point X))
rank≤ (arrows X Y) p = rank≤ Y (p (point X))
rank< (arrows X Y) p = rank< Y (p (point X))
raise (arrows X Y) k f = fun (λ x → raise Y k (run f x)) (λ p → raise≤ Y (reflexive k) (mono f p))
raise≤ (arrows X Y) p q x = raise≤ Y p (q x)
count< (arrows X Y) p q x = count< Y p (q x)
value< (arrows X Y) k p x = value< Y k (p x)
grows (arrows X Y) k f x = grows Y k (run f x)
join (arrows X Y) f g = fun (λ x → join Y (run f x) (run g x)) (λ p → join≤ Y (mono f p) (mono g p))
left≤ (arrows X Y) f g x = left≤ Y (run f x) (run g x)
right≤ (arrows X Y) f g x = right≤ Y (run f x) (run g x)
join≤ (arrows X Y) p q x = join≤ Y (p x) (q x)
join< (arrows X Y) p q x = join< Y (p x) (q x)

space : Type → Domain
space nat = numbers
space (A ⇒ B) = arrows (space A) (space B)

-- Application includes the argument's rank even when the function ignores it.
module Application (X Y : Domain) where
  apply : Monotone X Y → V X → V Y
  apply f a = raise Y (suc (rank X a)) (run f a)

  monotone : ∀ {f g a b} → Le (arrows X Y) f g → Le X a b → Le Y (apply f a) (apply g b)
  monotone {g = g} {a} p q = raise≤ Y (s≤ (rank≤ X q)) (compose Y (p a) (mono g q))

  operator : ∀ {f g} a → Lt (arrows X Y) f g → Lt Y (apply f a) (apply g a)
  operator a p = value< Y _ (p a)

  operand : ∀ f {a b} → Lt X a b → Lt Y (apply f a) (apply f b)
  operand f p = count< Y (s≤ (rank< X p)) (mono f (relax X p))

module Recursion (Y : Domain) where
  F = arrows numbers (arrows Y Y)
  module Predecessor = Application numbers (arrows Y Y)
  module RecursiveResult = Application Y Y

  advance : V F → Nat → V Y → V Y
  advance f n r = RecursiveResult.apply (Predecessor.apply f n) r

  advance≤ : ∀ {f g a b} n → Le F f g → Le Y a b → Le Y (advance f n a) (advance g n b)
  advance≤ {f} {g} n p q = RecursiveResult.monotone {f = Predecessor.apply f n} {g = Predecessor.apply g n}
    (Predecessor.monotone {f = f} {g} p (reflexive n)) q

  fold : V Y → V F → Nat → V Y
  fold b f zero = raise Y (suc (rank F f)) b
  fold b f (suc n) =
    let r = fold b f n in raise Y 1 (join Y r (advance f n r))

  branches≤ : ∀ {b c f g} n → Le Y b c → Le F f g → Le Y (fold b f n) (fold c g n)
  branches≤ {f = f} {g} zero p q = raise≤ Y (s≤ (rank≤ F {x = f} {g} q)) p
  branches≤ {b} {c} {f} {g} (suc n) p q =
    let ih = branches≤ {b} {c} {f} {g} n p q in raise≤ Y (reflexive 1) (join≤ Y ih (advance≤ {f} {g} n q ih))

  -- An increase in the previous result increases both operands of the join.
  advance< : ∀ {f g a b} n → Le F f g → Lt Y a b → Lt Y (advance f n a) (advance g n b)
  advance< {f} {g} {a} n p q = before Y (advance≤ {f} {g} n p (id≤ Y a))
    (RecursiveResult.operand (Predecessor.apply g n) q)

  next< : ∀ {b c f g} n → Le F f g → Lt Y (fold b f n) (fold c g n) →
          Lt Y (fold b f (suc n)) (fold c g (suc n))
  next< {f = f} {g} n q ih = value< Y 1 (join< Y ih (advance< {f} {g} n q ih))

  base< : ∀ {b c} f n → Lt Y b c → Lt Y (fold b f n) (fold c f n)
  base< f zero p = value< Y _ p
  base< f (suc n) p = next< n (id≤ F f) (base< f n p)

  step< : ∀ b {f g} n → Lt F f g → Lt Y (fold b f n) (fold b g n)
  step< b {f} {g} zero p = count< Y (s≤ (rank< F {x = f} {g} p)) (id≤ Y b)
  step< b {f} {g} (suc n) p = next< {b} {b} {f} {g} n (relax F {x = f} {g} p) (step< b {f} {g} n p)

  previous< : ∀ b f n → Lt Y (fold b f n) (fold b f (suc n))
  previous< b f n = before Y (left≤ Y _ _) (grows Y 0 _)

  contraction< : ∀ b f n → Lt Y (advance f n (fold b f n)) (fold b f (suc n))
  contraction< b f n = before Y (right≤ Y _ _) (grows Y 0 _)

  climb : (h : Nat → V Y) → (∀ k → Le Y (h k) (h (suc k))) →
          ∀ n {m} → m ≤ n → Le Y (h m) (h n)
  climb h edge zero z≤ = id≤ Y (h zero)
  climb h edge (suc n) z≤ = compose Y (climb h edge n z≤) (edge n)
  climb h edge (suc n) (s≤ p) = climb (λ k → h (suc k)) (λ k → edge (suc k)) n p

  index≤ : ∀ b f {m n} → m ≤ n → Le Y (fold b f m) (fold b f n)
  index≤ b f {n = n} = climb (fold b f) (λ k → relax Y (previous< b f k)) n

  index< : ∀ b f {m n} → m < n → Lt Y (fold b f m) (fold b f n)
  index< b f {m} p = after Y (previous< b f m) (index≤ b f p)

  monotone : ∀ {b c f g m n} → Le Y b c → Le F f g → m ≤ n → Le Y (fold b f m) (fold c g n)
  monotone {c = c} {g = g} {m} p q r = compose Y (branches≤ m p q) (index≤ c g r)

Env : Context → Set
Env Γ = ∀ {A} → Var Γ A → V (space A)

put : V (space A) → Env Γ → Env (extend Γ A)
put a ρ here = a
put a ρ (there x) = ρ x

EnvLe : Env Γ → Env Γ → Set
EnvLe {Γ} ρ θ = ∀ {A} (x : Var Γ A) → Le (space A) (ρ x) (θ x)

sameEnv : (ρ : Env Γ) → EnvLe ρ ρ
sameEnv ρ {A} x = id≤ (space A) (ρ x)

putLe : ∀ {a b : V (space A)} {ρ θ : Env Γ} → Le (space A) a b → EnvLe ρ θ → EnvLe (put {A = A} a ρ) (put b θ)
putLe q p here = q
putLe q p (there x) = p x

mutual
  interpret : Term Γ A → Env Γ → V (space A)
  interpret (var x) ρ = ρ x
  interpret z ρ = 0
  interpret (s n) ρ = suc (interpret n ρ)
  interpret (lam b) ρ = fun (λ a → interpret b (put a ρ)) (λ p → envMono b (putLe p (sameEnv ρ)))
  interpret (app {A} {B} f a) ρ = Application.apply (space A) (space B) (interpret f ρ) (interpret a ρ)
  interpret (bind {A} {B} a b) ρ =
    let x = interpret a ρ in raise (space B) (suc (rank (space A) x)) (interpret b (put x ρ))
  interpret (recN {A} b f n) ρ = Recursion.fold (space A) (interpret b ρ) (interpret f ρ) (interpret n ρ)

  envMono : (t : Term Γ A) {ρ θ : Env Γ} → EnvLe ρ θ → Le (space A) (interpret t ρ) (interpret t θ)
  envMono (var x) p = p x
  envMono z p = z≤
  envMono (s n) p = s≤ (envMono n p)
  envMono (lam {A} b) p x = envMono b (putLe (id≤ (space A) x) p)
  envMono (app {A} {B} f a) {ρ} {θ} p = Application.monotone (space A) (space B)
    {f = interpret f ρ} {interpret f θ} (envMono f p) (envMono a p)
  envMono (bind {A} {B} a b) p = raise≤ (space B) (s≤ (rank≤ (space A) (envMono a p)))
                                              (envMono b (putLe (envMono a p) p))
  envMono (recN {A} b f n) p = Recursion.monotone (space A) (envMono b p) (envMono f p) (envMono n p)

-- Only the direction needed to bound a contraction is required.
Fits : ∀ {W} → (k : NaturalConversion.Kit W) → Map W Γ Δ → Env Δ → Env Γ → Set
Fits {Γ = Γ} k σ ρ θ = ∀ {A} (x : Var Γ A) → Le (space A) (interpret (NaturalConversion.Kit.term k (σ x)) ρ) (θ x)

module WalkBound {W} (k : NaturalConversion.Kit W)
  (under : ∀ {Γ Δ A} {σ : Map W Γ Δ} {ρ : Env Δ} {θ : Env Γ} {a b : V (space A)} →
           Fits k σ ρ θ → Le (space A) a b → Fits k (lift {A = A} k σ) (put a ρ) (put b θ)) where
  bound : ∀ {Γ Δ A} (t : Term Γ A) {σ : Map W Γ Δ} {ρ : Env Δ} {θ : Env Γ} →
          Fits k σ ρ θ → Le (space A) (interpret (walk k σ t) ρ) (interpret t θ)
  bound (var x) p = p x
  bound z p = z≤
  bound (s n) p = s≤ (bound n p)
  bound (lam {A} b) p a = bound b (under p (id≤ (space A) a))
  bound (app {A} {B} f a) {σ} {ρ} {θ} p = Application.monotone (space A) (space B)
    {f = interpret (walk k σ f) ρ} {interpret f θ} (bound f p) (bound a p)
  bound (bind {A} {B} a b) p = raise≤ (space B) (s≤ (rank≤ (space A) (bound a p))) (bound b (under p (bound a p)))
  bound (recN {A} b f n) p = Recursion.monotone (space A) (bound b p) (bound f p) (bound n p)

underNames : ∀ {σ : Map Var Γ Δ} {ρ : Env Δ} {θ : Env Γ} {a b : V (space A)} →
             Fits names σ ρ θ → Le (space A) a b → Fits names (lift {A = A} names σ) (put a ρ) (put b θ)
underNames p q here = q
underNames p q (there x) = p x

underTerms : ∀ {σ : Map Term Γ Δ} {ρ : Env Δ} {θ : Env Γ} {a b : V (space A)} →
             Fits terms σ ρ θ → Le (space A) a b → Fits terms (lift {A = A} terms σ) (put a ρ) (put b θ)
underTerms p q here = q
underTerms {σ = σ} {ρ} p q (there {A = B} x) = compose (space B)
  (WalkBound.bound names underNames (σ x) (sameEnv ρ)) (p x)

opened : (b : Term (extend Γ A) B) (a : Term Γ A) (ρ : Env Γ) →
         Le (space B) (interpret (instantiate b a) ρ) (interpret b (put (interpret a ρ) ρ))
opened {A = A} b a ρ = WalkBound.bound terms underTerms b (λ { here → id≤ (space A) (interpret a ρ) ; (there x) → sameEnv ρ x })

-- One contraction, wherever it occurs. There is no reflexive step.
infix 4 _↦_
data _↦_ {Γ : Context} : ∀ {A} → Term Γ A → Term Γ A → Set where
  β : (b : Term (extend Γ A) B) (a : Term Γ A) → app (lam b) a ↦ instantiate b a
  ζ : (a : Term Γ A) (b : Term (extend Γ A) B) → bind a b ↦ instantiate b a
  atZero : (b : Term Γ A) (f : Term Γ (nat ⇒ A ⇒ A)) → recN b f z ↦ b
  atSucc : (b : Term Γ A) (f : Term Γ (nat ⇒ A ⇒ A)) (n : Term Γ nat) →
           recN b f (s n) ↦ app (app f n) (recN b f n)
  successor : ∀ {m n} → m ↦ n → s m ↦ s n
  body : ∀ {t u : Term (extend Γ A) B} → t ↦ u → lam t ↦ lam u
  operator : ∀ {f g : Term Γ (A ⇒ B)} {a} → f ↦ g → app f a ↦ app g a
  operand : ∀ {f : Term Γ (A ⇒ B)} {a b} → a ↦ b → app f a ↦ app f b
  initializer : ∀ {a c : Term Γ A} {b : Term (extend Γ A) B} → a ↦ c → bind a b ↦ bind c b
  scope : ∀ {a : Term Γ A} {b c : Term (extend Γ A) B} → b ↦ c → bind a b ↦ bind a c
  baseBranch : ∀ {b c : Term Γ A} {f n} → b ↦ c → recN b f n ↦ recN c f n
  stepBranch : ∀ {b : Term Γ A} {f g n} → f ↦ g → recN b f n ↦ recN b g n
  scrutinee : ∀ {b : Term Γ A} {f n m} → n ↦ m → recN b f n ↦ recN b f m

decreases : {t u : Term Γ A} → t ↦ u → (ρ : Env Γ) → Lt (space A) (interpret u ρ) (interpret t ρ)
decreases {A = B} (β b a) ρ = before (space B) (opened b a ρ) (grows (space B) _ _)
decreases {A = B} (ζ a b) ρ = before (space B) (opened b a ρ) (grows (space B) _ _)
decreases {A = A} (atZero b f) ρ = grows (space A) _ _
decreases {A = A} (atSucc b f n) ρ = Recursion.contraction< (space A) (interpret b ρ) (interpret f ρ) (interpret n ρ)
decreases (successor p) ρ = s≤ (decreases p ρ)
decreases (body p) ρ a = decreases p (put a ρ)
decreases (operator {A} {B} {f} {g} {a} p) ρ = Application.operator (space A) (space B)
  {f = interpret g ρ} {interpret f ρ} (interpret a ρ) (decreases p ρ)
decreases (operand {A} {B} {f} p) ρ = Application.operand (space A) (space B) (interpret f ρ) (decreases p ρ)
decreases (initializer {A} {B} {b = b} p) ρ = count< (space B) (s≤ (rank< (space A) (decreases p ρ)))
  (envMono b (putLe (relax (space A) (decreases p ρ)) (sameEnv ρ)))
decreases (scope {A} {B} {a} p) ρ = value< (space B) _ (decreases p (put (interpret a ρ) ρ))
decreases {A = A} (baseBranch {f = f} {n} p) ρ =
  Recursion.base< (space A) (interpret f ρ) (interpret n ρ) (decreases p ρ)
decreases {A = A} (stepBranch {b = b} {f} {g} {n} p) ρ =
  Recursion.step< (space A) (interpret b ρ) {interpret g ρ} {interpret f ρ} (interpret n ρ) (decreases p ρ)
decreases {A = A} (scrutinee {b = b} {f} p) ρ =
  Recursion.index< (space A) (interpret b ρ) (interpret f ρ) (decreases p ρ)

-- One fixed valuation suffices even for terms with free variables.
origin : Env Γ
origin {A = A} x = point (space A)

measure : Term Γ A → Nat
measure {A = A} t = rank (space A) (interpret t origin)

drops : {t u : Term Γ A} → t ↦ u → measure u < measure t
drops {A = A} {t} {u} p = rank< (space A) {x = interpret u origin} {interpret t origin} (decreases p origin)

Backward : Term Γ A → Term Γ A → Set
Backward u t = t ↦ u

descend : (t : Term Γ A) → Acc _<_ (measure t) → Acc Backward t
descend t (intro _ smaller) = intro t (λ u p → descend u (smaller (measure u) (drops p)))

terminates : (t : Term Γ A) → Acc Backward t
terminates t = descend t (accessible (measure t))

open import FunctionConversion using (Path; stop; _then_; append; meet; Empty)
import NaturalConfluence as P
open import OpenNaturalConversion using (Answer; result; normalize; readNormal; fixedNormal; fixedPath)
open import NaturalNormalForms using (Normal)

Sequence : Term Γ A → Term Γ A → Set
Sequence = Path _↦_

parallel : {t u : Term Γ A} → t ↦ u → t P.⇛ u
parallel (β b a) = P.call (P.stay b) (P.stay a)
parallel (ζ a b) = P.local′ (P.stay a) (P.stay b)
parallel (atZero b f) = P.base (P.stay b)
parallel (atSucc b f n) = P.step (P.stay b) (P.stay f) (P.stay n)
parallel (successor p) = P.succ′ (parallel p)
parallel (body p) = P.lam′ (parallel p)
parallel (operator {a = a} p) = P.app′ (parallel p) (P.stay a)
parallel (operand {f = f} p) = P.app′ (P.stay f) (parallel p)
parallel (initializer {b = b} p) = P.let′ (parallel p) (P.stay b)
parallel (scope {a = a} p) = P.let′ (P.stay a) (parallel p)
parallel (baseBranch {f = f} {n} p) = P.rec′ (parallel p) (P.stay f) (P.stay n)
parallel (stepBranch {b = b} {n = n} p) = P.rec′ (P.stay b) (parallel p) (P.stay n)
parallel (scrutinee {b = b} {f} p) = P.rec′ (P.stay b) (P.stay f) (parallel p)

calls : ∀ {f g : Term Γ (A ⇒ B)} {a b} → Sequence f g → Sequence a b → Sequence (app f a) (app g b)
calls {g = g} {a} p q = append (P.under (λ h → app h a) operator p) (P.under (app g) operand q)

lets : ∀ {a c : Term Γ A} {b d : Term (extend Γ A) B} → Sequence a c → Sequence b d →
       Sequence (bind a b) (bind c d)
lets {c = c} {b} p q = append (P.under (λ t → bind t b) initializer p) (P.under (bind c) scope q)

folds : ∀ {b c : Term Γ A} {f g n m} → Sequence b c → Sequence f g → Sequence n m →
        Sequence (recN b f n) (recN c g m)
folds {c = c} {f} {g} {n} p q r = append (P.under (λ b → recN b f n) baseBranch p)
  (append (P.under (λ h → recN c h n) stepBranch q) (P.under (recN c g) scrutinee r))

serialize : {t u : Term Γ A} → t P.⇛ u → Sequence t u
serialize (P.variable′ x) = stop
serialize P.zero′ = stop
serialize (P.succ′ p) = P.under s successor (serialize p)
serialize (P.lam′ p) = P.under lam body (serialize p)
serialize (P.app′ p q) = calls (serialize p) (serialize q)
serialize (P.let′ p q) = lets (serialize p) (serialize q)
serialize (P.rec′ p q r) = folds (serialize p) (serialize q) (serialize r)
serialize (P.call p q) = append (calls (P.under lam body (serialize p)) (serialize q)) (β _ _ then stop)
serialize (P.local′ p q) = append (lets (serialize p) (serialize q)) (ζ _ _ then stop)
serialize (P.base p) = atZero _ _ then serialize p
serialize (P.step p q r) = append (folds (serialize p) (serialize q) (P.under s successor (serialize r)))
                                  (atSucc _ _ _ then stop)

serializeAll : {t u : Term Γ A} → P.Steps t u → Sequence t u
serializeAll stop = stop
serializeAll (p then ps) = append (serialize p) (serializeAll ps)

-- From any chosen prefix, the computed normal form is still reachable.
finish : ∀ {t u : Term Γ A} (p : Sequence t u) (answer : Answer t) →
         Sequence u (readNormal (Answer.form answer))
finish p (result v eq) with P.common (NaturalConversion.chain
  (NaturalConversion.flip (P.pathEq (P.under (λ x → x) parallel p))) eq)
... | meet _ us ns with fixedPath (fixedNormal v) ns
...   | refl = serializeAll us

complete : ∀ {t u : Term Γ A} → Sequence t u → Sequence u (readNormal (Answer.form (normalize t)))
complete {t = t} p = finish p (normalize t)

Terminal : Term Γ A → Set
Terminal t = ∀ {u} → t ↦ u → Empty

irreducible : (v : Normal Γ A) → Terminal (readNormal v)
irreducible v p with fixedNormal v (parallel p)
... | refl = pastItself _ (drops p)

terminalPath : {u v : Term Γ A} → Terminal u → Sequence u v → u ≡ v
terminalPath terminal stop = refl
terminalPath terminal (p then ps) with terminal p
... | ()

endpoint : ∀ {t u : Term Γ A} → Sequence t u → Terminal u → u ≡ readNormal (Answer.form (normalize t))
endpoint p terminal = terminalPath terminal (complete p)

-- Ranks bound finite paths as well as ruling out infinite ones.
length : {t u : Term Γ A} → Sequence t u → Nat
length stop = 0
length (p then ps) = suc (length ps)

lengthBound : {t u : Term Γ A} (ps : Sequence t u) → (length ps + measure u) ≤ measure t
lengthBound stop = reflexive _
lengthBound (p then ps) = transitive (s≤ (lengthBound ps)) (drops p)

module Examples where
  -- At zero, reducing in the unused step is legal and adds a real contraction.
  unused : Term empty nat
  unused = recN z (lam (lam (bind z (var here)))) z

  direct : Sequence unused z
  direct = atZero _ _ then stop

  viaStep : Sequence unused z
  viaStep = stepBranch (body (body (ζ z (var here)))) then atZero _ _ then stop

  twoSteps : length viaStep ≡ 2
  twoSteps = refl

  exactBound : measure unused ≡ length viaStep
  exactBound = refl

  -- Reducing the scrutinee changes the input to a function-valued fold.
  open NaturalConversion using (numeral)

  callAtTen : Term empty nat → Term empty nat
  callAtTen n = app (recN (lam (var here)) (lam (lam (lam z))) n) (numeral 10)

  insideIndex : callAtTen (app (lam z) z) ↦ callAtTen z
  insideIndex = operator (scrutinee (β z z))

  rankBefore : measure (callAtTen (app (lam z) z)) ≡ 23
  rankBefore = refl

  rankAfter : measure (callAtTen z) ≡ 22
  rankAfter = refl
