{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module NaturalConversion where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (fst; snd)
open import FunctionTerms using (cong; cong₂; sym; _∙_)
open import NaturalNormalForms using (Type; nat; _⇒_; Context; empty; extend; Var; here; there; Empty)
open import NaturalEvaluation

private variable
  Γ Δ Θ Ξ : Context
  A B C : Type

Family = Context → Type → Set
Map : Family → Context → Context → Set
Map V Γ Δ = ∀ {A} → Var Γ A → V Δ A

record Kit (V : Family) : Set where
  field
    fresh : V (extend Γ A) A
    shift : V Γ A → V (extend Γ B) A
    term  : V Γ A → Term Γ A
open Kit

lift : ∀ {V} → Kit V → Map V Γ Δ → Map V (extend Γ A) (extend Δ A)
lift k σ here = fresh k
lift k σ (there x) = shift k (σ x)

walk : ∀ {V} → (k : Kit V) → Map V Γ Δ → Term Γ A → Term Δ A
walk k σ (var x) = term k (σ x)
walk k σ z = z
walk k σ (s t) = s (walk k σ t)
walk k σ (lam b) = lam (walk k (lift k σ) b)
walk k σ (app f a) = app (walk k σ f) (walk k σ a)
walk k σ (bind a b) = bind (walk k σ a) (walk k (lift k σ) b)
walk k σ (recN b f n) = recN (walk k σ b) (walk k σ f) (walk k σ n)

names : Kit Var
fresh names = here
shift names = there
term names = var

terms : Kit Term
fresh terms = var here
shift terms = walk names there
term terms t = t

cons : Term Δ A → Map Term Γ Δ → Map Term (extend Γ A) Δ
cons v σ here = v
cons v σ (there x) = σ x

cong₃ : ∀ {I J K L : Set} (f : I → J → K → L) {i i′ j j′ k k′} →
        i ≡ i′ → j ≡ j′ → k ≡ k′ → f i j k ≡ f i′ j′ k′
cong₃ f refl refl refl = refl

-- Composition for a pair of traversals reduces to the variable and binder cases.
module Compose {V W X} (k : Kit V) (l : Kit W) (m : Kit X)
  (Law : ∀ {Γ Δ Θ} → Map V Δ Θ → Map W Γ Δ → Map X Γ Θ → Set)
  (at : ∀ {Γ Δ Θ A} {σ : Map V Δ Θ} {τ : Map W Γ Δ} {υ : Map X Γ Θ} →
        Law σ τ υ → (x : Var Γ A) → walk k σ (term l (τ x)) ≡ term m (υ x))
  (under : ∀ {Γ Δ Θ A} {σ : Map V Δ Θ} {τ : Map W Γ Δ} {υ : Map X Γ Θ} →
           Law σ τ υ → Law (lift {A = A} k σ) (lift l τ) (lift m υ)) where

  fusion : ∀ {Γ Δ Θ A} {σ : Map V Δ Θ} {τ : Map W Γ Δ} {υ : Map X Γ Θ} →
           Law σ τ υ → (t : Term Γ A) → walk k σ (walk l τ t) ≡ walk m υ t
  fusion p (var x) = at p x
  fusion p z = refl
  fusion p (s t) = cong s (fusion p t)
  fusion p (lam b) = cong lam (fusion (under p) b)
  fusion p (app f a) = cong₂ app (fusion p f) (fusion p a)
  fusion p (bind a b) = cong₂ bind (fusion p a) (fusion (under p) b)
  fusion p (recN b f n) = cong₃ recN (fusion p b) (fusion p f) (fusion p n)

-- Renaming or substituting after a renaming needs only pointwise agreement.
module AfterRename {V} (k : Kit V) where
  Law : Map V Δ Θ → Map Var Γ Δ → Map V Γ Θ → Set
  Law {Γ = Γ} σ ρ τ = ∀ {A} (x : Var Γ A) → σ (ρ x) ≡ τ x

  under : {σ : Map V Δ Θ} {ρ : Map Var Γ Δ} {τ : Map V Γ Θ} →
          Law σ ρ τ → Law (lift {A = A} k σ) (lift names ρ) (lift k τ)
  under p here = refl
  under p (there x) = cong (shift k) (p x)

  open Compose k names k Law (λ p x → cong (term k) (p x)) under
    public using (fusion)

-- Moving a renaming under a newly introduced binder commutes with weakening.
shiftRen : (ρ : Map Var Γ Δ) (t : Term Γ A) →
           walk names (lift {A = B} names ρ) (walk names there t) ≡ walk names there (walk names ρ t)
shiftRen ρ t = AfterRename.fusion names {υ = λ x → there (ρ x)} (λ _ → refl) t ∙
               sym (AfterRename.fusion names {υ = λ x → there (ρ x)} (λ _ → refl) t)

module AfterSub {V} (k : Kit V)
  (freshLaw : ∀ {Γ A} → term k (fresh k {Γ = Γ} {A = A}) ≡ var here)
  (shiftLaw : ∀ {Γ Δ A B} (σ : Map V Γ Δ) (t : Term Γ A) →
     walk k (lift {A = B} k σ) (walk names there t) ≡ walk names there (walk k σ t)) where
  Law : Map V Δ Θ → Map Term Γ Δ → Map Term Γ Θ → Set
  Law {Γ = Γ} σ τ υ = ∀ {A} (x : Var Γ A) → walk k σ (τ x) ≡ υ x

  under : {σ : Map V Δ Θ} {τ : Map Term Γ Δ} {υ : Map Term Γ Θ} →
          Law σ τ υ → Law (lift {A = A} k σ) (lift terms τ) (lift terms υ)
  under p here = freshLaw
  under {σ = σ} {τ} p (there x) = shiftLaw σ (τ x) ∙ cong (walk names there) (p x)

  open Compose k terms terms Law (λ p x → p x) under public using (fusion)

shiftSub : (σ : Map Term Γ Δ) (t : Term Γ A) →
           walk terms (lift {A = B} terms σ) (walk names there t) ≡ walk names there (walk terms σ t)
shiftSub σ t = AfterRename.fusion terms {υ = λ x → walk names there (σ x)} (λ _ → refl) t ∙
               sym (AfterSub.fusion names refl shiftRen {υ = λ x → walk names there (σ x)} (λ _ → refl) t)

idUnder : {σ : Map Term Γ Γ} → (∀ {B} (x : Var Γ B) → σ x ≡ var x) →
          ∀ {B} (x : Var (extend Γ A) B) → lift terms σ x ≡ var x
idUnder p here = refl
idUnder p (there x) = cong (walk names there) (p x)

identitySub : {σ : Map Term Γ Γ} → (∀ {B} (x : Var Γ B) → σ x ≡ var x) →
              (t : Term Γ A) → walk terms σ t ≡ t
identitySub p (var x) = p x
identitySub p z = refl
identitySub p (s t) = cong s (identitySub p t)
identitySub p (lam b) = cong lam (identitySub (idUnder p) b)
identitySub p (app f a) = cong₂ app (identitySub p f) (identitySub p a)
identitySub p (bind a b) = cong₂ bind (identitySub p a) (identitySub (idUnder p) b)
identitySub p (recN b f n) = cong₃ recN (identitySub p b) (identitySub p f) (identitySub p n)

instantiate : Term (extend Γ A) B → Term Γ A → Term Γ B
instantiate b a = walk terms (cons a var) b

openBody : (σ : Map Term Γ Δ) (b : Term (extend Γ A) B) (a : Term Δ A) →
           instantiate (walk terms (lift terms σ) b) a ≡ walk terms (cons a σ) b
openBody {Γ = Γ} {A = A} σ b a = AfterSub.fusion terms refl shiftSub {υ = cons a σ} point b
  where
  point : ∀ {B} (x : Var (extend Γ A) B) → walk terms (cons a var) (lift terms σ x) ≡ cons a σ x
  point here = refl
  point (there x) = AfterRename.fusion terms {υ = var} (λ _ → refl) (σ x) ∙ identitySub (λ _ → refl) (σ x)

-- Typed equations, closed under each constructor and under equivalence.
infix 4 _≈_
data _≈_ {Γ : Context} : ∀ {A} → Term Γ A → Term Γ A → Set where
  same    : {t : Term Γ A} → t ≈ t
  flip    : {t u : Term Γ A} → t ≈ u → u ≈ t
  chain   : {t u v : Term Γ A} → t ≈ u → u ≈ v → t ≈ v
  succC   : {a b : Term Γ nat} → a ≈ b → s a ≈ s b
  lambdaC : {a b : Term (extend Γ A) B} → a ≈ b → lam a ≈ lam b
  applyC  : {f g : Term Γ (A ⇒ B)} {a b : Term Γ A} → f ≈ g → a ≈ b → app f a ≈ app g b
  letC    : {a a′ : Term Γ A} {b b′ : Term (extend Γ A) B} → a ≈ a′ → b ≈ b′ → bind a b ≈ bind a′ b′
  recC    : {b b′ : Term Γ A} {f f′ : Term Γ (nat ⇒ A ⇒ A)} {n n′ : Term Γ nat} →
            b ≈ b′ → f ≈ f′ → n ≈ n′ → recN b f n ≈ recN b′ f′ n′
  beta    : (b : Term (extend Γ A) B) (a : Term Γ A) → app (lam b) a ≈ instantiate b a
  zeta    : (a : Term Γ A) (b : Term (extend Γ A) B) → bind a b ≈ instantiate b a
  atZero  : (b : Term Γ A) (f : Term Γ (nat ⇒ A ⇒ A)) → recN b f z ≈ b
  atSucc  : (b : Term Γ A) (f : Term Γ (nat ⇒ A ⇒ A)) (n : Term Γ nat) →
            recN b f (s n) ≈ app (app f n) (recN b f n)

fromEq : {t u : Term Γ A} → t ≡ u → t ≈ u
fromEq refl = same

numeral : Nat → Term Γ nat
numeral zero = z
numeral (suc n) = s (numeral n)

mutual
  readValue : Value A → Term empty A
  readValue (num n) = numeral n
  readValue (closure b ρ) = lam (walk terms (lift terms (readEnv ρ)) b)

  readEnv : Env Γ → Map Term Γ empty
  readEnv nil ()
  readEnv (snoc ρ v) = cons (readValue v) (readEnv ρ)

readLookup : (ρ : Env Γ) (x : Var Γ A) → readEnv ρ x ≡ readValue (lookup x ρ)
readLookup (snoc ρ v) here = refl
readLookup (snoc ρ v) (there x) = readLookup ρ x

mutual
  readEval : {ρ : Env Γ} {t : Term Γ A} {v : Value A} →
             Eval ρ t v → walk terms (readEnv ρ) t ≈ readValue v
  readEval {ρ = ρ} (variable′ {x = x}) = fromEq (readLookup ρ x)
  readEval zero′ = same
  readEval (succ′ p) = succC (readEval p)
  readEval lambda′ = same
  readEval (apply′ p q c) = chain (applyC (readEval p) (readEval q)) (readCall c)
  readEval {ρ = ρ} (let′ {body = b} p q) =
    chain (letC (readEval p) same)
      (chain (zeta _ _) (chain (fromEq (openBody (readEnv ρ) b _)) (readEval q)))
  readEval (recurse′ p q r i) = chain (recC (readEval p) (readEval q) (readEval r)) (readIter i)

  readCall : ∀ {f : Value (A ⇒ B)} {x v} → Call f x v → app (readValue f) (readValue x) ≈ readValue v
  readCall (enter {ρ = ρ} {body = b} p) =
    chain (beta _ _) (chain (fromEq (openBody (readEnv ρ) b _)) (readEval p))

  readIter : ∀ {f : Value (nat ⇒ A ⇒ A)} {b n v} → Iter f b n v →
             recN (readValue b) (readValue f) (numeral n) ≈ readValue v
  readIter start = atZero _ _
  readIter (next i c d) = chain (atSucc _ _ _) (chain (applyC (readCall c) (readIter i)) (readCall d))

convertsToAnswer : (t : Term empty nat) → t ≈ numeral (fst (closedNat t))
convertsToAnswer t = chain (fromEq (sym (identitySub (λ ()) t))) (readEval (snd (closedNat t)))

-- Interpret the equations without assuming equality of functions in Agda.
D : Type → Set
D nat = Nat
D (A ⇒ B) = D A → D B

Rel : (A : Type) → D A → D A → Set
Rel nat m n = m ≡ n
Rel (A ⇒ B) f g = ∀ {x y} → Rel A x y → Rel B (f x) (g y)

reverseR : (A : Type) {x y : D A} → Rel A x y → Rel A y x
reverseR nat p = sym p
reverseR (A ⇒ B) p q = reverseR B (p (reverseR A q))

joinR : (A : Type) {x y z : D A} → Rel A x y → Rel A y z → Rel A x z
joinR nat = _∙_
joinR (A ⇒ B) p q r = joinR B (p r) (q (joinR A (reverseR A r) r))

DEnv : Context → Set
DEnv Γ = ∀ {A} → Var Γ A → D A

put : D A → DEnv Γ → DEnv (extend Γ A)
put a ρ here = a
put a ρ (there x) = ρ x

foldN : ∀ {X : Set} → X → (Nat → X → X) → Nat → X
foldN b f zero = b
foldN b f (suc n) = f n (foldN b f n)

interpret : Term Γ A → DEnv Γ → D A
interpret (var x) ρ = ρ x
interpret z ρ = zero
interpret (s t) ρ = suc (interpret t ρ)
interpret (lam b) ρ = λ a → interpret b (put a ρ)
interpret (app f a) ρ = interpret f ρ (interpret a ρ)
interpret (bind a b) ρ = interpret b (put (interpret a ρ) ρ)
interpret (recN b f n) ρ = foldN (interpret b ρ) (interpret f ρ) (interpret n ρ)

foldRel : {b b′ : D A} {f f′ : Nat → D A → D A} {n n′ : Nat} →
          Rel A b b′ → Rel (nat ⇒ A ⇒ A) f f′ → n ≡ n′ → Rel A (foldN b f n) (foldN b′ f′ n′)
foldRel {n = zero} p q refl = p
foldRel {A = A} {n = suc n} p q refl = q refl (foldRel {A = A} {n = n} p q refl)

Agree : DEnv Γ → DEnv Γ → Set
Agree {Γ} ρ θ = ∀ {A} (x : Var Γ A) → Rel A (ρ x) (θ x)

putAgree : {ρ θ : DEnv Γ} {a b : D A} → Agree ρ θ → Rel A a b → Agree (put a ρ) (put b θ)
putAgree p q here = q
putAgree p q (there x) = p x

interpretAgree : (t : Term Γ A) {ρ θ : DEnv Γ} → Agree ρ θ → Rel A (interpret t ρ) (interpret t θ)
interpretAgree (var x) p = p x
interpretAgree z p = refl
interpretAgree (s t) p = cong suc (interpretAgree t p)
interpretAgree (lam b) p q = interpretAgree b (putAgree p q)
interpretAgree (app f a) p = interpretAgree f p (interpretAgree a p)
interpretAgree (bind a b) p = interpretAgree b (putAgree p (interpretAgree a p))
interpretAgree (recN b f n) p = foldRel (interpretAgree b p) (interpretAgree f p) (interpretAgree n p)

interprets : ∀ {V} (k : Kit V) → Map V Γ Δ → DEnv Γ → DEnv Δ → Set
interprets {Γ = Γ} k σ ρ θ = ∀ {A} (x : Var Γ A) → Rel A (ρ x) (interpret (term k (σ x)) θ)

module WalkModel {V} (k : Kit V)
  (under : ∀ {Γ Δ A} {σ : Map V Γ Δ} {ρ : DEnv Γ} {θ : DEnv Δ} {a b : D A} →
    Agree θ θ → interprets k σ ρ θ → Rel A a b → interprets k (lift k σ) (put a ρ) (put b θ)) where

  soundWalk : ∀ {Γ Δ A} {σ : Map V Γ Δ} {ρ : DEnv Γ} {θ : DEnv Δ} (t : Term Γ A) →
              Agree θ θ → interprets k σ ρ θ → Rel A (interpret t ρ) (interpret (walk k σ t) θ)
  soundWalk (var x) self p = p x
  soundWalk z self p = refl
  soundWalk (s t) self p = cong suc (soundWalk t self p)
  soundWalk (lam {A = A} b) self p q =
    soundWalk b (putAgree self (joinR A (reverseR A q) q)) (under self p q)
  soundWalk (app f a) self p = soundWalk f self p (soundWalk a self p)
  soundWalk (bind {A = A} a b) self p =
    let q = soundWalk a self p
    in soundWalk b (putAgree self (joinR A (reverseR A q) q)) (under self p q)
  soundWalk (recN b f n) self p = foldRel (soundWalk b self p) (soundWalk f self p) (soundWalk n self p)

renameUnder : ∀ {σ : Map Var Γ Δ} {ρ : DEnv Γ} {θ : DEnv Δ} {a b : D A} →
              Agree θ θ → interprets names σ ρ θ → Rel A a b →
              interprets names (lift names σ) (put a ρ) (put b θ)
renameUnder self p q here = q
renameUnder self p q (there x) = p x

subUnder : ∀ {σ : Map Term Γ Δ} {ρ : DEnv Γ} {θ : DEnv Δ} {a b : D A} →
           Agree θ θ → interprets terms σ ρ θ → Rel A a b →
           interprets terms (lift terms σ) (put a ρ) (put b θ)
subUnder self p q here = q
subUnder {A = A} {σ = σ} self p q (there {A = B} x) = joinR B (p x)
  (WalkModel.soundWalk names renameUnder (σ x) (putAgree self (joinR A (reverseR A q) q)) self)

atBinder : {ρ θ : DEnv Γ} {a : D A} {t : Term Γ A} → Agree ρ θ → Rel A a (interpret t θ) →
           interprets terms (cons t var) (put a ρ) θ
atBinder p q here = q
atBinder p q (there x) = p x

rightSelf : {ρ θ : DEnv Γ} → Agree ρ θ → Agree θ θ
rightSelf p {A} x = joinR A (reverseR A (p x)) (p x)

sound : {t u : Term Γ A} {ρ θ : DEnv Γ} → t ≈ u → Agree ρ θ → Rel A (interpret t ρ) (interpret u θ)
sound (same {t = t}) p = interpretAgree t p
sound {A = A} (flip c) p = reverseR A (sound c (λ {B} x → reverseR B (p x)))
sound {A = A} (chain c d) p = joinR A (sound c p) (sound d (rightSelf p))
sound (succC c) p = cong suc (sound c p)
sound (lambdaC c) p q = sound c (putAgree p q)
sound (applyC c d) p = sound c p (sound d p)
sound (letC c d) p = sound d (putAgree p (sound c p))
sound (recC c d e) p = foldRel (sound c p) (sound d p) (sound e p)
sound (beta b a) p = WalkModel.soundWalk terms subUnder b (rightSelf p) (atBinder p (interpretAgree a p))
sound (zeta a b) p = WalkModel.soundWalk terms subUnder b (rightSelf p) (atBinder p (interpretAgree a p))
sound (atZero b f) p = interpretAgree b p
sound (atSucc b f n) p = interpretAgree f p (interpretAgree n p)
  (foldRel (interpretAgree b p) (interpretAgree f p) (interpretAgree n p))

emptyD : DEnv empty
emptyD ()

numeralD : (n : Nat) → interpret (numeral n) emptyD ≡ n
numeralD zero = refl
numeralD (suc n) = cong suc (numeralD n)

answer : Term empty nat → Nat
answer t = fst (closedNat t)

equalAnswers : {t u : Term empty nat} → t ≈ u → answer t ≡ answer u
equalAnswers {t} {u} c = sym (numeralD (answer t)) ∙
  (sound {ρ = emptyD} {θ = emptyD}
    (chain (flip (convertsToAnswer t)) (chain c (convertsToAnswer u))) (λ ()) ∙ numeralD (answer u))

fromAnswers : {t u : Term empty nat} → answer t ≡ answer u → t ≈ u
fromAnswers {t} {u} p = chain (convertsToAnswer t) (chain (fromEq (cong numeral p)) (flip (convertsToAnswer u)))

open import FunctionChecking using (Decide; yes; no; incomplete)
open import FunctionNormalization using (natEq)

compareClosed : (t u : Term empty nat) → Decide (t ≈ u)
compareClosed t u with natEq (answer t) (answer u)
... | yes p = yes (fromAnswers p)
... | no different = no (λ c → different (equalAnswers c))
... | incomplete ()

five : Term empty nat
five = app addThree (s (s z))

-- The first computation doubles three; the second calls a function built by recursion.
twoWaysToSix : doubleThree ≈ s five
twoWaysToSix = fromAnswers refl

sixCannotBeFive : doubleThree ≈ five → Empty
sixCannotBeFive c with equalAnswers c
... | ()
