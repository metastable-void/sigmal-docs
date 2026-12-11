{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module FunctionTyping where

open import FunctionTerms
open import FunctionConversion using (U; Both; both; equal; universeInjective)
open import LocalDefinitions

data Context : Set where
  nil : Context
  param : Context → Term → Context
  local : Context → Term → Term → Context

env : Context → Env
env nil = empty
env (param Γ A) = assume (env Γ)
env (local Γ A v) = define (env Γ) v

data Lookup : Context → Nat → Term → Set where
  hereP : ∀ {Γ A} → Lookup (param Γ A) 0 (ren suc A)
  hereD : ∀ {Γ A v} → Lookup (local Γ A v) 0 (ren suc A)
  skipP : ∀ {Γ A i B} → Lookup Γ i B → Lookup (param Γ A) (suc i) (ren suc B)
  skipD : ∀ {Γ A v i B} → Lookup Γ i B → Lookup (local Γ A v) (suc i) (ren suc B)

maxN : Nat → Nat → Nat
maxN zero j = j
maxN (suc i) zero = suc i
maxN (suc i) (suc j) = suc (maxN i j)

-- Named rigid declarations can be bound at the outside of a judgment.
infix 3 _⊢_∶_
data _⊢_∶_ (Γ : Context) : Term → Term → Set where
  variable′ : ∀ {i A} → Lookup Γ i A → Γ ⊢ var i ∶ A
  universe′ : ∀ i → Γ ⊢ U i ∶ U (suc i)
  product : ∀ {A B i j} → Γ ⊢ A ∶ U i → param Γ A ⊢ B ∶ U j →
            Γ ⊢ Pi A B ∶ U (maxN i j)
  lambda : ∀ {A B t i j} → Γ ⊢ A ∶ U i → param Γ A ⊢ B ∶ U j →
           param Γ A ⊢ t ∶ B → Γ ⊢ Lam A B t ∶ Pi A B
  apply′ : ∀ {A B f a} → Γ ⊢ f ∶ Pi A B → Γ ⊢ a ∶ A → Γ ⊢ App f a ∶ (B [ a ])
  let′ : ∀ {A v t B i} → Γ ⊢ A ∶ U i → Γ ⊢ v ∶ A → local Γ A v ⊢ t ∶ B →
         Γ ⊢ Let A v t ∶ (B [ v ])
  convert : ∀ {t A B j} → Γ ⊢ t ∶ A → Γ ⊢ B ∶ U j → In (env Γ) A B → Γ ⊢ t ∶ B

-- Well-formed starting contexts supply a type for every assumption and definition.
data Valid : Context → Set where
  nil✓ : Valid nil
  param✓ : ∀ {Γ A i} → Valid Γ → Γ ⊢ A ∶ U i → Valid (param Γ A)
  local✓ : ∀ {Γ A v i} → Valid Γ → Γ ⊢ A ∶ U i → Γ ⊢ v ∶ A → Valid (local Γ A v)

record Renames (Γ Δ : Context) (ρ : Ren) : Set where
  constructor renames
  field
    position : ∀ {i A} → Lookup Γ i A → Lookup Δ (ρ i) (ren ρ A)
    body : ∀ {i v} → Body (env Γ) i v → Body (env Δ) (ρ i) (ren ρ v)
open Renames

liftP : ∀ {Γ Δ ρ} (A : Term) → Renames Γ Δ ρ →
        Renames (param Γ A) (param Δ (ren ρ A)) (liftR inner ρ)
position (liftP {ρ = ρ} A m) hereP rewrite renWeaken ρ A = hereP
position (liftP {ρ = ρ} A m) (skipP {B = B} p) rewrite renWeaken ρ B = skipP (position m p)
body (liftP {ρ = ρ} A m) (pastVar {v = v} p) rewrite renWeaken ρ v = pastVar (body m p)

liftD : ∀ {Γ Δ ρ} (A v : Term) → Renames Γ Δ ρ →
        Renames (local Γ A v) (local Δ (ren ρ A) (ren ρ v)) (liftR inner ρ)
position (liftD {ρ = ρ} A v m) hereD rewrite renWeaken ρ A = hereD
position (liftD {ρ = ρ} A v m) (skipD {B = B} p) rewrite renWeaken ρ B = skipD (position m p)
body (liftD {ρ = ρ} A v m) newest rewrite renWeaken ρ v = newest
body (liftD {ρ = ρ} A v m) (pastDef {v = w} p) rewrite renWeaken ρ w = pastDef (body m p)

renameTyped : ∀ {Γ Δ ρ t T} → Renames Γ Δ ρ → Γ ⊢ t ∶ T → Δ ⊢ ren ρ t ∶ ren ρ T
renameTyped m (variable′ p) = variable′ (position m p)
renameTyped m (universe′ i) = universe′ i
renameTyped m (product a b) = product (renameTyped m a) (renameTyped (liftP _ m) b)
renameTyped m (lambda a b t) = lambda (renameTyped m a) (renameTyped (liftP _ m) b)
                                      (renameTyped (liftP _ m) t)
renameTyped {ρ = ρ} m (apply′ {B = B} {a = a} f x) rewrite renSingle ρ B a =
  apply′ (renameTyped m f) (renameTyped m x)
renameTyped {ρ = ρ} m (let′ {v = v} {B = B} a x t) rewrite renSingle ρ B v =
  let′ (renameTyped m a) (renameTyped m x) (renameTyped (liftD _ _ m) t)
renameTyped {ρ = ρ} m (convert t b p) =
  convert (renameTyped m t) (renameTyped m b) (renameIn ρ (λ q → unfold (body m q)) p)

weakenP : ∀ {Γ A} → Renames Γ (param Γ A) suc
weakenP = renames skipP pastVar

weakenD : ∀ {Γ A v} → Renames Γ (local Γ A v) suc
weakenD = renames skipD pastDef

record Assigns (Γ Δ : Context) (σ : Sub) : Set where
  constructor assigns
  field
    typed : ∀ {i A} → Lookup Γ i A → Δ ⊢ σ i ∶ sub σ A
    equations : Respects (env Γ) (env Δ) σ
open Assigns

assignParam : ∀ {Γ Δ σ A x} → Assigns Γ Δ σ → Δ ⊢ x ∶ sub σ A →
              Assigns (param Γ A) Δ (consSub x σ)
typed (assignParam {σ = σ} {A} {x} m p) hereP
  rewrite subRen (consSub x σ) suc σ (λ _ → refl) A = p
typed (assignParam {σ = σ} {x = x} m p) (skipP {B = B} q)
  rewrite subRen (consSub x σ) suc σ (λ _ → refl) B = typed m q
equations (assignParam {σ = σ} {x = x} m p) (pastVar {v = v} q)
  rewrite subRen (consSub x σ) suc σ (λ _ → refl) v = equations m q

-- A mapped definition must preserve the equation used when the source unfolds it.
assignLocal : ∀ {Γ Δ σ A v x} → Assigns Γ Δ σ → Δ ⊢ x ∶ sub σ A →
              In (env Δ) x (sub σ v) → Assigns (local Γ A v) Δ (consSub x σ)
typed (assignLocal {σ = σ} {A = A} {x = x} m p eq) hereD
  rewrite subRen (consSub x σ) suc σ (λ _ → refl) A = p
typed (assignLocal {σ = σ} {x = x} m p eq) (skipD {B = B} q)
  rewrite subRen (consSub x σ) suc σ (λ _ → refl) B = typed m q
equations (assignLocal {σ = σ} {v = v} {x} m p eq) newest
  rewrite subRen (consSub x σ) suc σ (λ _ → refl) v = eq
equations (assignLocal {σ = σ} {x = x} m p eq) (pastDef {v = w} q)
  rewrite subRen (consSub x σ) suc σ (λ _ → refl) w = equations m q

underP : ∀ {Γ Δ σ} (A : Term) → Assigns Γ Δ σ →
         Assigns (param Γ A) (param Δ (sub σ A)) (liftS inner σ)
typed (underP {σ = σ} A m) hereP rewrite expandShift σ (liftS inner σ) (λ i → refl) A =
  variable′ hereP
typed (underP {σ = σ} A m) (skipP {B = B} p)
  rewrite expandShift σ (liftS inner σ) (λ i → refl) B = renameTyped weakenP (typed m p)
equations (underP {σ = σ} A m) = underAssumption σ (equations m)

underD : ∀ {Γ Δ σ} (A v : Term) → Assigns Γ Δ σ →
         Assigns (local Γ A v) (local Δ (sub σ A) (sub σ v)) (liftS inner σ)
typed (underD {σ = σ} A v m) hereD rewrite expandShift σ (liftS inner σ) (λ i → refl) A =
  variable′ hereD
typed (underD {σ = σ} A v m) (skipD {B = B} p)
  rewrite expandShift σ (liftS inner σ) (λ i → refl) B = renameTyped weakenD (typed m p)
equations (underD {σ = σ} A v m) = underDefinition σ v (equations m)

substitute : ∀ {Γ Δ σ t T} → Assigns Γ Δ σ → Γ ⊢ t ∶ T → Δ ⊢ sub σ t ∶ sub σ T
substitute m (variable′ p) = typed m p
substitute m (universe′ i) = universe′ i
substitute m (product a b) = product (substitute m a) (substitute (underP _ m) b)
substitute m (lambda a b t) = lambda (substitute m a) (substitute (underP _ m) b)
                                     (substitute (underP _ m) t)
substitute {σ = σ} m (apply′ {B = B} {a = a} f x) rewrite subSingle σ B a =
  apply′ (substitute m f) (substitute m x)
substitute {σ = σ} m (let′ {v = v} {B = B} a x t) rewrite subSingle σ B v =
  let′ (substitute m a) (substitute m x) (substitute (underD _ _ m) t)
substitute {σ = σ} m (convert t b p) =
  convert (substitute m t) (substitute m b) (substIn σ (equations m) p)

argument : ∀ {Γ A a} → Γ ⊢ a ∶ A → Assigns (param Γ A) Γ (single a)
typed (argument {A = A} {a} x) hereP rewrite dropRaised a A = x
typed (argument {a = a} x) (skipP {B = B} p) rewrite dropRaised a B = variable′ p
equations (argument {a = a} x) = supply a

initializer : ∀ {Γ A v} → Γ ⊢ v ∶ A → Assigns (local Γ A v) Γ (single v)
typed (initializer {A = A} {v} x) hereD rewrite dropRaised v A = x
typed (initializer {v = v} x) (skipD {B = B} p) rewrite dropRaised v B = variable′ p
equations (initializer {v = v} x) = discharge v

record Formed (Γ : Context) (A : Term) : Set where
  pattern
  constructor atLevel
  field
    level : Nat
    formation : Γ ⊢ A ∶ U level
open Formed

lookupFormed : ∀ {Γ i A} → Valid Γ → Lookup Γ i A → Formed Γ A
lookupFormed (param✓ g a) hereP = atLevel _ (renameTyped weakenP a)
lookupFormed (local✓ g a x) hereD = atLevel _ (renameTyped weakenD a)
lookupFormed (param✓ g a) (skipP p) with lookupFormed g p
... | atLevel _ b = atLevel _ (renameTyped weakenP b)
lookupFormed (local✓ g a x) (skipD p) with lookupFormed g p
... | atLevel _ b = atLevel _ (renameTyped weakenD b)

productParts : ∀ {Γ A B T} → Γ ⊢ Pi A B ∶ T → Both (Formed Γ A) (Formed (param Γ A) B)
productParts (product a b) = both (atLevel _ a) (atLevel _ b)
productParts (convert p _ _) = productParts p

typeFormed : ∀ {Γ t T} → Valid Γ → Γ ⊢ t ∶ T → Formed Γ T
typeFormed g (variable′ p) = lookupFormed g p
typeFormed g (universe′ i) = atLevel _ (universe′ (suc i))
typeFormed g (product {i = i} {j} _ _) = atLevel _ (universe′ (maxN i j))
typeFormed g (lambda a b t) = atLevel _ (product a b)
typeFormed g (apply′ f x) with productParts (formation (typeFormed g f))
... | both _ (atLevel j b) = atLevel j (substitute (argument x) b)
typeFormed g (let′ a x t) with typeFormed (local✓ g a x) t
... | atLevel j b = atLevel j (substitute (initializer x) b)
typeFormed g (convert t b p) = atLevel _ b

record LambdaParts (Γ : Context) (A B t T : Term) : Set where
  pattern
  constructor abstraction
  field
    domain : Formed Γ A
    result : Formed (param Γ A) B
    term : param Γ A ⊢ t ∶ B
    matches : In (env Γ) (Pi A B) T

lambdaParts : ∀ {Γ A B t T} → Γ ⊢ Lam A B t ∶ T → LambdaParts Γ A B t T
lambdaParts (lambda a b t) = abstraction (atLevel _ a) (atLevel _ b) t (raw equal)
lambdaParts (convert l _ p) with lambdaParts l
... | abstraction a b t q = abstraction a b t (trans q p)

betaTyped : ∀ {Γ A B t a T} → Valid Γ → Γ ⊢ App (Lam A B t) a ∶ T → Γ ⊢ (t [ a ]) ∶ T
betaTyped g (convert f b p) = convert (betaTyped g f) b p
betaTyped {a = a} g (apply′ f x) with lambdaParts f | productParts (formation (typeFormed g f))
... | abstraction (atLevel _ sortA) _ t endpoints | both _ (atLevel _ sortD)
  with localPiInjective endpoints
... | both domains codomains = convert
  (substitute (argument (convert x sortA (reverse domains))) t)
  (substitute (argument x) sortD) (substIn (single a) (supply a) codomains)

-- A reduction can happen in a type annotation, or beneath a binder that unfolds.
data Reduce (Γ : Env) : Term → Term → Set where
  fromBody : ∀ {i v} → Body Γ i v → Reduce Γ (var i) v
  betaR : ∀ {A B t a} → Reduce Γ (App (Lam A B t) a) (t [ a ])
  letR : ∀ {A v t} → Reduce Γ (Let A v t) (t [ v ])
  piDomain : ∀ {A C B} → Reduce Γ A C → Reduce Γ (Pi A B) (Pi C B)
  piResult : ∀ {A B D} → Reduce (assume Γ) B D → Reduce Γ (Pi A B) (Pi A D)
  lamDomain : ∀ {A C B t} → Reduce Γ A C → Reduce Γ (Lam A B t) (Lam C B t)
  lamResult : ∀ {A B D t} → Reduce (assume Γ) B D → Reduce Γ (Lam A B t) (Lam A D t)
  lamBody : ∀ {A B t u} → Reduce (assume Γ) t u → Reduce Γ (Lam A B t) (Lam A B u)
  function : ∀ {f g a} → Reduce Γ f g → Reduce Γ (App f a) (App g a)
  operand : ∀ {f a b} → Reduce Γ a b → Reduce Γ (App f a) (App f b)
  letType : ∀ {A C v t} → Reduce Γ A C → Reduce Γ (Let A v t) (Let C v t)
  letValue : ∀ {A v w t} → Reduce Γ v w → Reduce Γ (Let A v t) (Let A w t)
  insideLet : ∀ {A v t u} → Reduce (define Γ v) t u → Reduce Γ (Let A v t) (Let A v u)

instantiateEq : ∀ {Γ a b} (t : Term) → In Γ a b → In Γ (t [ a ]) (t [ b ])
instantiateEq {Γ} {a} {b} t p = instances (single a) (single b) t same
  where
    same : ∀ i → In Γ (single a i) (single b i)
    same zero = p
    same (suc i) = raw equal

appEq : ∀ {Γ f g a b} → In Γ f g → In Γ a b → In Γ (App f a) (App g b)
appEq {Γ} {f} {g} {a} {b} p q = fromExpanded (chain
  (mapConversion (λ h → App h (sub (expand Γ) a)) (λ r → keep (r ▸ stay _ ▸ done)) (expanded p))
  (mapConversion (App (sub (expand Γ) g)) (λ r → keep (stay _ ▸ r ▸ done)) (expanded q)))
  where open import FunctionConversion

asEquation : ∀ {Γ t u} → Reduce Γ t u → In Γ t u
asEquation (fromBody p) = unfold p
asEquation betaR = raw (step (beta (stay _) (stay _))) where open import FunctionConversion
asEquation letR = raw (step (zeta (stay _) (stay _))) where open import FunctionConversion
asEquation (piDomain p) = localPi (asEquation p) (raw equal)
asEquation (piResult p) = localPi (raw equal) (asEquation p)
asEquation (lamDomain p) = localLam (asEquation p) (raw equal) (raw equal)
asEquation (lamResult p) = localLam (raw equal) (asEquation p) (raw equal)
asEquation (lamBody p) = localLam (raw equal) (raw equal) (asEquation p)
asEquation (function p) = appEq (asEquation p) (raw equal)
asEquation (operand p) = appEq (raw equal) (asEquation p)
asEquation (letType p) = trans (asEquation letR) (reverse (asEquation letR))
asEquation (letValue {t = t} p) = trans (asEquation letR)
  (trans (instantiateEq t (asEquation p)) (reverse (asEquation letR)))
asEquation (insideLet p) = letBody (asEquation p)

-- Retype under the same variables when their types or defining equations change.
recontext : ∀ {Γ Δ t T} → (∀ {i A} → Lookup Γ i A → Δ ⊢ var i ∶ A) →
  (∀ {i v} → Body (env Γ) i v → In (env Δ) (var i) v) → Γ ⊢ t ∶ T → Δ ⊢ t ∶ T
recontext {Γ} {Δ} {t} {T} positions bodies proof = restore (substitute mapping proof)
  where
    mapping : Assigns Γ Δ var
    typed mapping {A = A} p rewrite subId var (λ _ → refl) A = positions p
    equations mapping {v = v} p rewrite subId var (λ _ → refl) v = bodies p
    restore : Δ ⊢ sub var t ∶ sub var T → Δ ⊢ t ∶ T
    restore p rewrite subId var (λ _ → refl) t | subId var (λ _ → refl) T = p

changeParam : ∀ {Γ A C t T i} → Γ ⊢ A ∶ U i → In (env Γ) A C →
              param Γ A ⊢ t ∶ T → param Γ C ⊢ t ∶ T
changeParam {Γ} {A} {C} a eq = recontext positions unfold
  where
    positions : ∀ {i B} → Lookup (param Γ A) i B → param Γ C ⊢ var i ∶ B
    positions hereP = convert (variable′ hereP) (renameTyped weakenP a)
      (renameIn suc (λ p → unfold (pastVar p)) (reverse eq))
    positions (skipP p) = variable′ (skipP p)

changeLocal : ∀ {Γ A C v w t T i} → Γ ⊢ A ∶ U i → In (env Γ) A C → In (env Γ) v w →
              local Γ A v ⊢ t ∶ T → local Γ C w ⊢ t ∶ T
changeLocal {Γ} {A} {C} {v} {w} a eq val = recontext positions bodies
  where
    positions : ∀ {i B} → Lookup (local Γ A v) i B → local Γ C w ⊢ var i ∶ B
    positions hereD = convert (variable′ hereD) (renameTyped weakenD a)
      (renameIn suc (λ p → unfold (pastDef p)) (reverse eq))
    positions (skipD p) = variable′ (skipD p)
    bodies : ∀ {i t} → Body (define (env Γ) v) i t → In (define (env Γ) w) (var i) t
    bodies newest = trans (unfold newest)
      (renameIn suc (λ p → unfold (pastDef p)) (reverse val))
    bodies (pastDef p) = unfold (pastDef p)

lookupValue : ∀ {Γ i A v} → Valid Γ → Lookup Γ i A → Body (env Γ) i v → Γ ⊢ v ∶ A
lookupValue (param✓ g a) hereP ()
lookupValue (local✓ g a x) hereD newest = renameTyped weakenD x
lookupValue (param✓ g a) (skipP p) (pastVar q) = renameTyped weakenP (lookupValue g p q)
lookupValue (local✓ g a x) (skipD p) (pastDef q) = renameTyped weakenD (lookupValue g p q)

preserve : ∀ {Γ t u T} → Valid Γ → Γ ⊢ t ∶ T → Reduce (env Γ) t u → Γ ⊢ u ∶ T
preserve g (convert t b eq) p = convert (preserve g t p) b eq
preserve g (variable′ x) (fromBody p) = lookupValue g x p
preserve g (product a b) (piDomain p) = product (preserve g a p) (changeParam a (asEquation p) b)
preserve g (product a b) (piResult p) = product a (preserve (param✓ g a) b p)
preserve g (lambda a b t) (lamDomain p) = convert
  (lambda (preserve g a p) (changeParam a (asEquation p) b) (changeParam a (asEquation p) t))
  (product a b) (localPi (reverse (asEquation p)) (raw equal))
preserve g (lambda a b t) (lamResult p) = convert
  (lambda a b′ (convert t b′ (asEquation p))) (product a b)
  (localPi (raw equal) (reverse (asEquation p)))
  where b′ = preserve (param✓ g a) b p
preserve g (lambda a b t) (lamBody p) = lambda a b (preserve (param✓ g a) t p)
preserve g (apply′ f x) betaR = betaTyped g (apply′ f x)
preserve g (apply′ f x) (function p) = apply′ (preserve g f p) x
preserve g call@(apply′ {B = B} f x) (operand p) = convert (apply′ f (preserve g x p))
  (formation (typeFormed g call)) (instantiateEq B (reverse (asEquation p)))
preserve g (let′ a x t) letR = substitute (initializer x) t
preserve g (let′ a x t) (letType p) = let′ a′ (convert x a′ (asEquation p))
  (changeLocal a (asEquation p) (raw equal) t)
  where a′ = preserve g a p
preserve g l@(let′ {B = B} a x t) (letValue p) = convert
  (let′ a (preserve g x p) (changeLocal a (raw equal) (asEquation p) t))
  (formation (typeFormed g l)) (instantiateEq B (reverse (asEquation p)))
preserve g (let′ a x t) (insideLet p) = let′ a x (preserve (local✓ g a x) t p)

-- For this annotated grammar every term has at most one type up to conversion.
lookupUnique : ∀ {Γ i A B} → Lookup Γ i A → Lookup Γ i B → A ≡ B
lookupUnique hereP hereP = refl
lookupUnique hereD hereD = refl
lookupUnique (skipP p) (skipP q) = cong (ren suc) (lookupUnique p q)
lookupUnique (skipD p) (skipD q) = cong (ren suc) (lookupUnique p q)

unique : ∀ {Γ t A B} → Γ ⊢ t ∶ A → Γ ⊢ t ∶ B → In (env Γ) A B
unique (convert p _ eq) q = trans (reverse eq) (unique p q)
unique p (convert q _ eq) = trans (unique p q) eq
unique (variable′ p) (variable′ q) = raw (equality (lookupUnique p q))
unique (universe′ _) (universe′ _) = raw equal
unique (product a b) (product c d)
  with universeInjective (expanded (unique a c)) | universeInjective (expanded (unique b d))
... | refl | refl = raw equal
unique (lambda _ _ _) (lambda _ _ _) = raw equal
unique (apply′ {a = a} f _) (apply′ g _) with localPiInjective (unique f g)
... | both _ results = substIn (single a) (supply a) results
unique (let′ {v = v} _ _ t) (let′ _ _ u) = substIn (single v) (discharge v) (unique t u)

-- Under A : U 0, instantiate a dependent result and retain its outer A.
smallIdentityType : Term
smallIdentityType = Pi (var 0) (var 1)

poly : Term
poly = Lam (U 0) smallIdentityType (Lam (var 0) (var 1) (var 0))

polyChecked : ∀ {Γ} → Γ ⊢ poly ∶ Pi (U 0) smallIdentityType
polyChecked = lambda (universe′ 0) (product (variable′ hereP) (variable′ (skipP hereP)))
  (lambda (variable′ hereP) (variable′ (skipP hereP)) (variable′ hereP))

oneType : Context
oneType = param nil (U 0)

oneType✓ : Valid oneType
oneType✓ = param✓ nil✓ (universe′ 0)

specialized : oneType ⊢ Lam (var 0) (var 1) (var 0) ∶ Pi (var 0) (var 1)
specialized = preserve oneType✓ (apply′ polyChecked (variable′ hereP)) betaR

-- let T : U 0 = (let S : U 0 = A in S) in (λ z : T. z), with result annotation A.
innerAlias : Term
innerAlias = Let (U 0) (var 0) (var 0)

innerChecked : oneType ⊢ innerAlias ∶ U 0
innerChecked = let′ (universe′ 0) (variable′ hereP) (variable′ hereD)

aliasedBody : Term
aliasedBody = Lam (var 0) (var 2) (var 0)

oldResult : Term
oldResult = Pi innerAlias (var 1)

original : oneType ⊢ Let (U 0) innerAlias aliasedBody ∶ oldResult
original = let′ (universe′ 0) innerChecked
  (lambda (variable′ hereD) (variable′ (skipP (skipD hereP)))
    (convert (variable′ hereP) (variable′ (skipP (skipD hereP)))
             (trans (unfold (pastVar newest)) (asEquation letR))))

newInitializer : oneType ⊢ Let (U 0) (var 0) aliasedBody ∶ oldResult
newInitializer = preserve oneType✓ original (letValue letR)

dischargedAlias : oneType ⊢ Lam (var 0) (var 1) (var 0) ∶ oldResult
dischargedAlias = preserve oneType✓ newInitializer letR
