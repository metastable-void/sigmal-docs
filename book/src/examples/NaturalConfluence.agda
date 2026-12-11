{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module NaturalConfluence where

open import FunctionTerms using (_≡_; refl; sym; _∙_)
open import FunctionConversion using (Join; meet; Path; stop; _then_; append)
open import NaturalNormalForms using (Context; Type; Var; nat; _⇒_; extend; here; there)
open import NaturalEvaluation using (Term; var; z; s; lam; app; bind; recN)
open import NaturalConversion using (Map; lift; walk; names; terms; cons; instantiate; openBody;
  shiftRen; shiftSub; _≈_; same; chain; flip; lambdaC; succC;
  applyC; letC; recC; beta; zeta; atZero; atSucc)

module AfterRename = NaturalConversion.AfterRename
module AfterSub = NaturalConversion.AfterSub

private variable
  Γ Δ : Context
  A B : Type

-- Develop any number of redexes already present in the input.
infix 4 _⇛_
data _⇛_ {Γ : Context} : ∀ {A} → Term Γ A → Term Γ A → Set where
  variable′ : (x : Var Γ A) → var x ⇛ var x
  zero′ : z ⇛ z
  succ′ : ∀ {m n} → m ⇛ n → s m ⇛ s n
  lam′ : ∀ {b c : Term (extend Γ A) B} → b ⇛ c → lam b ⇛ lam c
  app′ : ∀ {f g : Term Γ (A ⇒ B)} {a b} → f ⇛ g → a ⇛ b → app f a ⇛ app g b
  let′ : ∀ {a a′ : Term Γ A} {b b′ : Term (extend Γ A) B} →
         a ⇛ a′ → b ⇛ b′ → bind a b ⇛ bind a′ b′
  rec′ : ∀ {b b′ : Term Γ A} {f f′ n n′} →
         b ⇛ b′ → f ⇛ f′ → n ⇛ n′ → recN b f n ⇛ recN b′ f′ n′
  call : ∀ {b b′ : Term (extend Γ A) B} {a a′} →
         b ⇛ b′ → a ⇛ a′ → app (lam b) a ⇛ instantiate b′ a′
  local′ : ∀ {a a′ : Term Γ A} {b b′ : Term (extend Γ A) B} →
           a ⇛ a′ → b ⇛ b′ → bind a b ⇛ instantiate b′ a′
  base : ∀ {b b′ : Term Γ A} {f} → b ⇛ b′ → recN b f z ⇛ b′
  step : ∀ {b b′ : Term Γ A} {f f′ n n′} → b ⇛ b′ → f ⇛ f′ → n ⇛ n′ →
         recN b f (s n) ⇛ app (app f′ n′) (recN b′ f′ n′)

stay : (t : Term Γ A) → t ⇛ t
stay (var x) = variable′ x
stay z = zero′
stay (s n) = succ′ (stay n)
stay (lam b) = lam′ (stay b)
stay (app f a) = app′ (stay f) (stay a)
stay (bind a b) = let′ (stay a) (stay b)
stay (recN b f n) = rec′ (stay b) (stay f) (stay n)

renameOpen : (ρ : Map Var Γ Δ) (b : Term (extend Γ A) B) (a : Term Γ A) →
  walk names ρ (instantiate b a) ≡ instantiate (walk names (lift names ρ) b) (walk names ρ a)
renameOpen ρ b a = AfterSub.fusion names refl shiftRen {υ = cons (walk names ρ a) (λ x → var (ρ x))}
  (λ { here → refl ; (there x) → refl }) b ∙
  sym (AfterRename.fusion terms {υ = cons (walk names ρ a) (λ x → var (ρ x))}
    (λ { here → refl ; (there x) → refl }) b)

subOpen : (σ : Map Term Γ Δ) (b : Term (extend Γ A) B) (a : Term Γ A) →
  walk terms σ (instantiate b a) ≡ instantiate (walk terms (lift terms σ) b) (walk terms σ a)
subOpen σ b a = AfterSub.fusion terms refl shiftSub {υ = cons (walk terms σ a) σ}
  (λ { here → refl ; (there x) → refl }) b ∙ sym (openBody σ b (walk terms σ a))

renameStep : (ρ : Map Var Γ Δ) {t u : Term Γ A} → t ⇛ u → walk names ρ t ⇛ walk names ρ u
renameStep ρ (variable′ x) = variable′ (ρ x)
renameStep ρ zero′ = zero′
renameStep ρ (succ′ n) = succ′ (renameStep ρ n)
renameStep ρ (lam′ b) = lam′ (renameStep (lift names ρ) b)
renameStep ρ (app′ f a) = app′ (renameStep ρ f) (renameStep ρ a)
renameStep ρ (let′ a b) = let′ (renameStep ρ a) (renameStep (lift names ρ) b)
renameStep ρ (rec′ b f n) = rec′ (renameStep ρ b) (renameStep ρ f) (renameStep ρ n)
renameStep ρ (call {b′ = b′} {a′ = a′} b a) rewrite renameOpen ρ b′ a′ =
  call (renameStep (lift names ρ) b) (renameStep ρ a)
renameStep ρ (local′ {a′ = a′} {b′ = b′} a b) rewrite renameOpen ρ b′ a′ =
  local′ (renameStep ρ a) (renameStep (lift names ρ) b)
renameStep ρ (base b) = base (renameStep ρ b)
renameStep ρ (step b f n) = step (renameStep ρ b) (renameStep ρ f) (renameStep ρ n)

Parallel : Map Term Γ Δ → Map Term Γ Δ → Set
Parallel {Γ} σ τ = ∀ {A} (x : Var Γ A) → σ x ⇛ τ x

beneath : {σ τ : Map Term Γ Δ} → Parallel σ τ → Parallel (lift {A = A} terms σ) (lift terms τ)
beneath p here = variable′ here
beneath p (there x) = renameStep there (p x)

subStep : {σ τ : Map Term Γ Δ} → Parallel σ τ → {t u : Term Γ A} →
          t ⇛ u → walk terms σ t ⇛ walk terms τ u
subStep p (variable′ x) = p x
subStep p zero′ = zero′
subStep p (succ′ n) = succ′ (subStep p n)
subStep p (lam′ b) = lam′ (subStep (beneath p) b)
subStep p (app′ f a) = app′ (subStep p f) (subStep p a)
subStep p (let′ a b) = let′ (subStep p a) (subStep (beneath p) b)
subStep p (rec′ b f n) = rec′ (subStep p b) (subStep p f) (subStep p n)
subStep {τ = τ} p (call {b′ = b′} {a′ = a′} b a) rewrite subOpen τ b′ a′ =
  call (subStep (beneath p) b) (subStep p a)
subStep {τ = τ} p (local′ {a′ = a′} {b′ = b′} a b) rewrite subOpen τ b′ a′ =
  local′ (subStep p a) (subStep (beneath p) b)
subStep p (base b) = base (subStep p b)
subStep p (step b f n) = step (subStep p b) (subStep p f) (subStep p n)

openStep : {b c : Term (extend Γ A) B} {a d : Term Γ A} →
           b ⇛ c → a ⇛ d → instantiate b a ⇛ instantiate c d
openStep b a = subStep (λ { here → a ; (there x) → variable′ x }) b

-- A successor contraction duplicates both the predecessor and the step.
residual : ∀ {b b′ : Term Γ A} {f f′ n n′} → b ⇛ b′ → f ⇛ f′ → n ⇛ n′ →
  app (app f n) (recN b f n) ⇛ app (app f′ n′) (recN b′ f′ n′)
residual b f n = app′ (app′ f n) (rec′ b f n)

diamond : {t u v : Term Γ A} → t ⇛ u → t ⇛ v → Join _⇛_ u v
diamond (variable′ x) (variable′ .x) = meet _ (variable′ x) (variable′ x)
diamond zero′ zero′ = meet _ zero′ zero′
diamond (succ′ p) (succ′ q) with diamond p q
... | meet _ l r = meet _ (succ′ l) (succ′ r)
diamond (lam′ p) (lam′ q) with diamond p q
... | meet _ l r = meet _ (lam′ l) (lam′ r)
diamond (app′ f a) (app′ g b) with diamond f g | diamond a b
... | meet _ l r | meet _ x y = meet _ (app′ l x) (app′ r y)
diamond (app′ (lam′ p) a) (call q b) with diamond p q | diamond a b
... | meet _ l r | meet _ x y = meet _ (call l x) (openStep r y)
diamond (call p a) (app′ (lam′ q) b) with diamond p q | diamond a b
... | meet _ l r | meet _ x y = meet _ (openStep l x) (call r y)
diamond (call p a) (call q b) with diamond p q | diamond a b
... | meet _ l r | meet _ x y = meet _ (openStep l x) (openStep r y)
diamond (let′ a p) (let′ b q) with diamond a b | diamond p q
... | meet _ x y | meet _ l r = meet _ (let′ x l) (let′ y r)
diamond (let′ a p) (local′ b q) with diamond a b | diamond p q
... | meet _ x y | meet _ l r = meet _ (local′ x l) (openStep r y)
diamond (local′ a p) (let′ b q) with diamond a b | diamond p q
... | meet _ x y | meet _ l r = meet _ (openStep l x) (local′ y r)
diamond (local′ a p) (local′ b q) with diamond a b | diamond p q
... | meet _ x y | meet _ l r = meet _ (openStep l x) (openStep r y)
diamond (rec′ b f n) (rec′ c g m) with diamond b c | diamond f g | diamond n m
... | meet _ bl br | meet _ fl fr | meet _ nl nr = meet _ (rec′ bl fl nl) (rec′ br fr nr)
diamond (base b) (base c) = diamond b c
diamond (base b) (rec′ c _ zero′) with diamond b c
... | meet _ l r = meet _ l (base r)
diamond (rec′ b _ zero′) (base c) with diamond b c
... | meet _ l r = meet _ (base l) r
diamond (step b f n) (step c g m) with diamond b c | diamond f g | diamond n m
... | meet _ bl br | meet _ fl fr | meet _ nl nr = meet _ (residual bl fl nl) (residual br fr nr)
diamond (rec′ b f (succ′ n)) (step c g m) with diamond b c | diamond f g | diamond n m
... | meet _ bl br | meet _ fl fr | meet _ nl nr = meet _ (step bl fl nl) (residual br fr nr)
diamond (step b f n) (rec′ c g (succ′ m)) with diamond b c | diamond f g | diamond n m
... | meet _ bl br | meet _ fl fr | meet _ nl nr = meet _ (residual bl fl nl) (step br fr nr)

Steps : Term Γ A → Term Γ A → Set
Steps = Path _⇛_

strip : {t u v : Term Γ A} → t ⇛ u → Steps t v → Join Steps u v
strip p stop = meet _ stop (p then stop)
strip p (q then qs) with diamond p q
... | meet _ l r with strip r qs
...   | meet _ xs ys = meet _ (l then xs) ys

confluent : {t u v : Term Γ A} → Steps t u → Steps t v → Join Steps u v
confluent stop qs = meet _ qs stop
confluent (p then ps) qs with strip p qs
... | meet _ xs ys with confluent ps xs
...   | meet _ ls rs = meet _ ls (append ys rs)

fork : {t u : Term Γ A} → t ⇛ u → Join Steps t u
fork p = meet _ (p then stop) stop

under : ∀ {I J : Set} {R : I → I → Set} {S : J → J → Set} (F : I → J) →
        (∀ {x y} → R x y → S (F x) (F y)) → ∀ {x y} → Path R x y → Path S (F x) (F y)
under F h stop = stop
under F h (p then ps) = h p then under F h ps

join₁ : ∀ {Δ} (F : Term Γ A → Term Δ B) → (∀ {x y} → x ⇛ y → F x ⇛ F y) →
        ∀ {x y} → Join Steps x y → Join Steps (F x) (F y)
join₁ F h (meet _ xs ys) = meet _ (under F h xs) (under F h ys)

join₂ : ∀ {Γ Δ Θ A B C} (F : Term Γ A → Term Δ B → Term Θ C) →
        (∀ {x x′ y y′} → x ⇛ x′ → y ⇛ y′ → F x y ⇛ F x′ y′) →
        ∀ {x x′ y y′} → Join Steps x x′ → Join Steps y y′ → Join Steps (F x y) (F x′ y′)
join₂ F h {y = y} {y′} (meet w xs xs′) (meet v ys ys′) =
  meet (F w v) (append (under (λ a → F a y) (λ p → h p (stay y)) xs) tail)
               (append (under (λ a → F a y′) (λ p → h p (stay y′)) xs′) tail′)
  where
  tail = under (F w) (h (stay w)) ys
  tail′ = under (F w) (h (stay w)) ys′

transJoin : {t u v : Term Γ A} → Join Steps t u → Join Steps u v → Join Steps t v
transJoin (meet _ xs ys) (meet _ us vs) with confluent ys us
... | meet _ ls rs = meet _ (append xs ls) (append vs rs)

common : {t u : Term Γ A} → t ≈ u → Join Steps t u
common same = meet _ stop stop
common (flip p) with common p
... | meet w l r = meet w r l
common (chain p q) = transJoin (common p) (common q)
common (succC p) = join₁ s succ′ (common p)
common (lambdaC p) = join₁ lam lam′ (common p)
common (applyC p q) = join₂ app app′ (common p) (common q)
common (letC p q) = join₂ bind let′ (common p) (common q)
common (recC {b′ = b′} {f′ = f′} {n = n} p q r) =
  transJoin (join₂ (λ b f → recN b f n) (λ x y → rec′ x y (stay n)) (common p) (common q))
            (join₁ (recN b′ f′) (rec′ (stay b′) (stay f′)) (common r))
common (beta b a) = fork (call (stay b) (stay a))
common (zeta a b) = fork (local′ (stay a) (stay b))
common (atZero b f) = fork (base (stay b))
common (atSucc b f n) = fork (step (stay b) (stay f) (stay n))

parallelEq : {t u : Term Γ A} → t ⇛ u → t ≈ u
parallelEq (variable′ x) = same
parallelEq zero′ = same
parallelEq (succ′ p) = succC (parallelEq p)
parallelEq (lam′ p) = lambdaC (parallelEq p)
parallelEq (app′ p q) = applyC (parallelEq p) (parallelEq q)
parallelEq (let′ p q) = letC (parallelEq p) (parallelEq q)
parallelEq (rec′ p q r) = recC (parallelEq p) (parallelEq q) (parallelEq r)
parallelEq (call p q) = chain (applyC (lambdaC (parallelEq p)) (parallelEq q)) (beta _ _)
parallelEq (local′ p q) = chain (letC (parallelEq p) (parallelEq q)) (zeta _ _)
parallelEq (base p) = chain (atZero _ _) (parallelEq p)
parallelEq (step p q r) = chain (recC (parallelEq p) (parallelEq q) (succC (parallelEq r))) (atSucc _ _ _)

pathEq : {t u : Term Γ A} → Steps t u → t ≈ u
pathEq stop = same
pathEq (p then ps) = chain (parallelEq p) (pathEq ps)

fromCommon : {t u : Term Γ A} → Join Steps t u → t ≈ u
fromCommon (meet _ l r) = chain (pathEq l) (flip (pathEq r))
