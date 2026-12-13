{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module FunctionTyping where

open import FunctionTerms
open import FunctionConversion using (U; Both; both; equal; universeInjective)
open import LocalDefinitions

open import Agda.Builtin.Bool using (false)
open import RawTyping false public hiding (Covers; Field; head; next; renameField; subField; Row; emptyRow;
                                          column; Entries; complete; value; table′; literal′; get′;
                                          renameRow; renameEntries; subRow; subEntries; fieldFormed)
open Assigns
open Formed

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
