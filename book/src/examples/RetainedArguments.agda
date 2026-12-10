{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RetainedArguments where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)
open import NaturalNormalForms using (Type; nat; _⇒_; Context; empty; extend; Var; here; there; Empty)
open import NaturalEvaluation

-- A removed slot can have unknown contents or a known natural value.
data Fact : Type → Set where
  unknown : ∀ {A} → Fact A
  known : Nat → Fact nat

data Plan : Context → Context → Set where
  end : Plan empty empty
  keep : ∀ {Γ Δ A} → Plan Γ Δ → Plan (extend Γ A) (extend Δ A)
  omit : ∀ {Γ Δ A} → Plan Γ Δ → Fact A → Plan (extend Γ A) Δ

data Ref (Δ : Context) : Type → Set where
  slot : ∀ {A} → Var Δ A → Ref Δ A
  constant : Nat → Ref Δ nat

shift : ∀ {Δ A B} → Ref Δ A → Ref (extend Δ B) A
shift (slot x) = slot (there x)
shift (constant n) = constant n

data Found : ∀ {Γ Δ A} → Plan Γ Δ → Var Γ A → Ref Δ A → Set where
  newest : ∀ {Γ Δ A} {p : Plan Γ Δ} → Found (keep {A = A} p) here (slot here)
  older : ∀ {Γ Δ A B} {p : Plan Γ Δ} {x : Var Γ A} {r} →
          Found p x r → Found (keep {A = B} p) (there x) (shift r)
  supplied : ∀ {Γ Δ} {p : Plan Γ Δ} {n} → Found (omit p (known n)) here (constant n)
  past : ∀ {Γ Δ A B} {p : Plan Γ Δ} {f : Fact B} {x : Var Γ A} {r} →
         Found p x r → Found (omit p f) (there x) r

locate : ∀ {Γ Δ A} (p : Plan Γ Δ) (x : Var Γ A) → Maybe (Σ (Ref Δ A) (Found p x))
locate end ()
locate (keep p) here = just (_ , newest)
locate (keep p) (there x) with locate p x
... | nothing = nothing
... | just (r , hit) = just (shift r , older hit)
locate (omit p unknown) here = nothing
locate (omit p (known n)) here = just (constant n , supplied)
locate (omit p f) (there x) with locate p x
... | nothing = nothing
... | just (r , hit) = just (r , past hit)

numeral : ∀ {Δ} → Nat → Term Δ nat
numeral zero = z
numeral (suc n) = s (numeral n)

termOf : ∀ {Δ A} → Ref Δ A → Term Δ A
termOf (slot x) = var x
termOf (constant n) = numeral n

-- Translation follows the existing term grammar. A new local binder is retained.
data Translates {Γ Δ} (p : Plan Γ Δ) : ∀ {A} → Term Γ A → Term Δ A → Set where
  ref : ∀ {A} {x : Var Γ A} {r} → Found p x r → Translates p (var x) (termOf r)
  zeroT : Translates p z z
  succT : ∀ {n m} → Translates p n m → Translates p (s n) (s m)
  lambdaT : ∀ {A B} {t : Term (extend Γ A) B} {u} →
            Translates (keep p) t u → Translates p (lam t) (lam u)
  appT : ∀ {A B} {f : Term Γ (A ⇒ B)} {g a b} →
         Translates p f g → Translates p a b → Translates p (app f a) (app g b)
  letT : ∀ {A B} {a : Term Γ A} {t : Term (extend Γ A) B} {b u} →
         Translates p a b → Translates (keep p) t u → Translates p (bind a t) (bind b u)
  recT : ∀ {A} {b : Term Γ A} {c f g n m} → Translates p b c →
         Translates p f g → Translates p n m → Translates p (recN b f n) (recN c g m)

translate : ∀ {Γ Δ A} (p : Plan Γ Δ) (t : Term Γ A) →
            Maybe (Σ (Term Δ A) (Translates p t))
translate p (var x) with locate p x
... | nothing = nothing
... | just (r , hit) = just (termOf r , ref hit)
translate p z = just (z , zeroT)
translate p (s n) with translate p n
... | just (m , a) = just (s m , succT a)
... | nothing = nothing
translate p (lam t) with translate (keep p) t
... | just (u , a) = just (lam u , lambdaT a)
... | nothing = nothing
translate p (app f a) with translate p f | translate p a
... | just (g , fg) | just (b , ab) = just (app g b , appT fg ab)
... | _ | _ = nothing
translate p (bind a t) with translate p a | translate (keep p) t
... | just (b , ab) | just (u , tu) = just (bind b u , letT ab tu)
... | _ | _ = nothing
translate p (recN b f n) with translate p b | translate p f | translate p n
... | just (c , bc) | just (g , fg) | just (m , nm) = just (recN c g m , recT bc fg nm)
... | _ | _ | _ = nothing

data Agrees : ∀ {A} → Fact A → Value A → Set where
  any : ∀ {A} {v : Value A} → Agrees unknown v
  exact : ∀ n → Agrees (known n) (num n)

mutual
  data Related : ∀ {A} → Value A → Value A → Set where
    number : ∀ n → Related (num n) (num n)
    function : ∀ {Γ Δ A B} {p : Plan Γ Δ} {t : Term (extend Γ A) B} {u ρ σ} →
               Translates (keep p) t u → Envs p ρ σ → Related (closure t ρ) (closure u σ)

  data Envs : ∀ {Γ Δ} → Plan Γ Δ → Env Γ → Env Δ → Set where
    emptyEnv : Envs end nil nil
    keeping : ∀ {Γ Δ A} {p : Plan Γ Δ} {ρ σ} {v w : Value A} →
              Envs p ρ σ → Related v w → Envs (keep p) (snoc ρ v) (snoc σ w)
    omitting : ∀ {Γ Δ A} {p : Plan Γ Δ} {ρ σ} {f : Fact A} {v} →
               Envs p ρ σ → Agrees f v → Envs (omit p f) (snoc ρ v) σ

valueOf : ∀ {Δ A} → Ref Δ A → Env Δ → Value A
valueOf (slot x) σ = lookup x σ
valueOf (constant n) σ = num n

eval-num : ∀ {Δ} {σ : Env Δ} n → Eval σ (numeral n) (num n)
eval-num zero = zero′
eval-num (suc n) = succ′ (eval-num n)

eval-ref : ∀ {Δ A} (r : Ref Δ A) {σ} → Eval σ (termOf r) (valueOf r σ)
eval-ref (slot x) = variable′
eval-ref (constant n) = eval-num n

lookup-related : ∀ {Γ Δ A} {p : Plan Γ Δ} {x : Var Γ A} {r ρ σ} →
                 Found p x r → Envs p ρ σ → Related (lookup x ρ) (valueOf r σ)
lookup-related newest (keeping e vw) = vw
lookup-related (older {r = slot _} a) (keeping e _) = lookup-related a e
lookup-related (older {r = constant _} a) (keeping e _) = lookup-related a e
lookup-related supplied (omitting _ (exact n)) = number n
lookup-related (past a) (omitting e _) = lookup-related a e

record Result {A} (v : Value A) (P : Value A → Set) : Set where
  constructor result
  pattern
  field
    output : Value A
    related : Related v output
    evidence : P output

mutual
  simulate : ∀ {Γ Δ A} {p : Plan Γ Δ} {t : Term Γ A} {u ρ σ v} →
             Eval ρ t v → Translates p t u → Envs p ρ σ → Result v (Eval σ u)
  simulate variable′ (ref {r = r} a) e = result _ (lookup-related a e) (eval-ref r)
  simulate zero′ zeroT e = result _ (number zero) zero′
  simulate (succ′ ev) (succT a) e with simulate ev a e
  ... | result _ (number n) q = result _ (number (suc n)) (succ′ q)
  simulate lambda′ (lambdaT a) e = result _ (function a e) lambda′
  simulate (apply′ f a c) (appT fg ab) e with simulate f fg e | simulate a ab e
  ... | result _ ff ef | result _ xy ea with simulate-call c ff xy
  ...   | result _ vw ec = result _ vw (apply′ ef ea ec)
  simulate (let′ a t) (letT ab tu) e with simulate a ab e
  ... | result _ xy ea with simulate t tu (keeping e xy)
  ...   | result _ vw eb = result _ vw (let′ ea eb)
  simulate (recurse′ b f n i) (recT bc fg nm) e with simulate b bc e | simulate f fg e | simulate n nm e
  ... | result _ bb eb | result _ ff ef | result _ (number _) en with simulate-iter i ff bb
  ...   | result _ vw ei = result _ vw (recurse′ eb ef en ei)

  simulate-call : ∀ {A B} {f g : Value (A ⇒ B)} {x y v} →
                  Call f x v → Related f g → Related x y → Result v (Call g y)
  simulate-call (enter t) (function tu env) xy with simulate t tu (keeping env xy)
  ... | result _ vw ev = result _ vw (enter ev)

  simulate-iter : ∀ {A} {f g : Value (nat ⇒ A ⇒ A)} {b c n v} →
                  Iter f b n v → Related f g → Related b c → Result v (Iter g c n)
  simulate-iter start ff bb = result _ bb start
  simulate-iter (next {n = n} i a b) ff base with simulate-iter i ff base | simulate-call a ff (number n)
  ... | result _ ih ei | result _ gg ea with simulate-call b gg ih
  ...   | result _ vw eb = result _ vw (next ei ea eb)

observe : ∀ {Γ Δ} {p : Plan Γ Δ} {t : Term Γ nat} {u ρ σ} →
          Translates p t u → GoodEnv ρ → Envs p ρ σ →
          Σ Nat (λ n → Σ (Eval ρ t (num n)) (λ _ → Eval σ u (num n)))
observe {t = t} tu good env with termGood t good
... | done (num n) ev _ with simulate ev tu env
...   | result _ (number .n) small = n , ev , small

-- The newest slot contains the payload, and the older slot contains the level.
drop-level : Fact nat → Plan (extend (extend empty nat) nat) (extend empty nat)
drop-level f = keep (omit end f)

payload-use : translate (drop-level unknown) (var here) ≡ just (var here , ref newest)
payload-use = refl

level-use : translate (drop-level unknown) (var (there here)) ≡ nothing
level-use = refl

specialized : ∀ n → translate (drop-level (known n)) (var (there here)) ≡
              just (numeral n , ref (older supplied))
specialized n = refl

wrong-specialization : Agrees (known 0) (num 1) → Empty
wrong-specialization ()

under-lambda : translate (drop-level unknown) (lam {A = nat} (var (there here))) ≡
               just (lam (var (there here)) , lambdaT (ref (older newest)))
under-lambda = refl

captured-level : translate (drop-level unknown) (lam {A = nat} (var (there (there here)))) ≡ nothing
captured-level = refl

specialized-capture : ∀ n → translate (drop-level (known n)) (lam {A = nat} (var (there (there here)))) ≡
                      just (lam (numeral n) , lambdaT (ref (older (older supplied))))
specialized-capture n = refl

cannot-recover : (f : Nat → Nat) → f 42 ≡ 0 → f 42 ≡ 1 → Empty
cannot-recover f at-zero at-one with f 42 | at-zero | at-one
... | zero  | _  | ()
... | suc n | () | _

-- This conservative pass refuses an occurrence inside an unused initializer.
dead : Term (extend (extend empty nat) nat) nat
dead = bind (var (there here)) (var (there here))

check-dead : translate (drop-level unknown) dead ≡ nothing
check-dead = refl

dead-result : ∀ u x → Eval (snoc (snoc nil (num u)) (num x)) dead (num x)
dead-result u x = let′ variable′ variable′
