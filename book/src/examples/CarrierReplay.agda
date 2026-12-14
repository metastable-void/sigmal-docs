{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module CarrierReplay where

open import FunctionTerms
open import FunctionConversion using (U; equal; universeInjective)
open import FunctionTyping
open import LocalDefinitions using (In; assume; define; raw; trans; reverse; expanded)
open import FamilyConstructors using (Result; ready; unavailable; unfinished; _>>=_)
import UniformFieldLevels as L
open import LevelModel using (_≤_; z≤; s≤; ≤-trans)
open Formed

Contexts = Nat → Context

private variable
  Γ : Context
  Δ : Contexts
  A B v t T : Term
  i j : Nat

alias : Context → Term → Contexts
alias Γ v n = local (param Γ (U n)) (U n) v

-- Vary the level of the carrier and, if present, its transparent alias.
data Change : Context → Contexts → Set where
  carrier : Change (param Γ (U i)) (λ n → param Γ (U n))
  aliased : Change (alias Γ v i) (alias Γ v)
  underParam : Change Γ Δ → Change (param Γ A) (λ n → param (Δ n) A)
  underLocal : Change Γ Δ → Change (local Γ A v) (λ n → local (Δ n) A v)

unchanged : Change Γ Δ → ∀ n → env (Δ n) ≡ env Γ
unchanged carrier n = refl
unchanged aliased n = refl
unchanged (underParam c) n = cong assume (unchanged c n)
unchanged (underLocal {v = v} c) n = cong (λ e → define e v) (unchanged c n)

Fixed : Contexts → Term → Term → Set
Fixed Δ t T = ∀ n → Δ n ⊢ t ∶ T

data Rebuilt (Δ : Contexts) (t : Term) : Term → Set where
  fixed : Fixed Δ t T → Rebuilt Δ t T
  -- Products can add a fixed lower bound to the varying universe.
  sort : (k : Nat) → (∀ n → Δ n ⊢ t ∶ U (maxN k n)) → Rebuilt Δ t (U i)

exact : Rebuilt Δ t T → Result (Fixed Δ t T)
exact (fixed p) = ready p
exact (sort _ _) = unavailable

forms : Rebuilt Δ t (U i) → ∀ n → Formed (Δ n) t
forms (fixed p) n = atLevel _ (p n)
forms (sort k p) n = atLevel _ (p n)

slot : Change Γ Δ → Lookup Γ i T → Rebuilt Δ (var i) T
slot carrier hereP = sort 0 (λ n → variable′ hereP)
slot carrier (skipP p) = fixed (λ _ → variable′ (skipP p))
slot aliased hereD = sort 0 (λ n → variable′ hereD)
slot aliased (skipD hereP) = sort 0 (λ n → variable′ (skipD hereP))
slot aliased (skipD (skipP p)) = fixed (λ _ → variable′ (skipD (skipP p)))
slot (underParam c) hereP = fixed (λ _ → variable′ hereP)
slot (underParam c) (skipP p) with slot c p
... | fixed q = fixed (λ n → renameTyped weakenP (q n))
... | sort k q = sort k (λ n → renameTyped weakenP (q n))
slot (underLocal c) hereD = fixed (λ _ → variable′ hereD)
slot (underLocal c) (skipD p) with slot c p
... | fixed q = fixed (λ n → renameTyped weakenD (q n))
... | sort k q = sort k (λ n → renameTyped weakenD (q n))

private
  comm : ∀ i j → maxN i j ≡ maxN j i
  comm zero zero = refl
  comm zero (suc j) = refl
  comm (suc i) zero = refl
  comm (suc i) (suc j) = cong suc (comm i j)

  assoc : ∀ i j n → maxN i (maxN j n) ≡ maxN (maxN i j) n
  assoc zero j n = refl
  assoc (suc i) zero n = refl
  assoc (suc i) (suc j) zero = refl
  assoc (suc i) (suc j) (suc n) = cong suc (assoc i j n)

  twice : ∀ n → maxN n n ≡ n
  twice zero = refl
  twice (suc n) = cong suc (twice n)

  together : ∀ i j n → maxN (maxN i n) (maxN j n) ≡ maxN (maxN i j) n
  together i j n rewrite sym (assoc i n (maxN j n)) | assoc n j n | comm n j
                       | sym (assoc j n n) | twice n = assoc i j n

  transport : ∀ {Γ t i j} → i ≡ j → Γ ⊢ t ∶ U i → Γ ⊢ t ∶ U j
  transport refl q = q

  piType : Rebuilt Δ A (U i) → Rebuilt (λ n → param (Δ n) A) B (U j) →
           Rebuilt Δ (Pi A B) (U (maxN i j))
  piType (fixed a) (fixed b) = fixed λ n → product (a n) (b n)
  piType {i = i} (fixed a) (sort j b) =
    sort (maxN i j) λ n → transport (assoc i j n) (product (a n) (b n))
  piType {j = j} (sort i a) (fixed b) =
    sort (maxN j i) λ n → transport (comm (maxN i n) j ∙ assoc j i n) (product (a n) (b n))
  piType (sort i a) (sort j b) =
    sort (maxN i j) λ n → transport (together i j n) (product (a n) (b n))

  letResult : Rebuilt Δ A (U i) → Fixed Δ v A → Rebuilt (λ n → local (Δ n) A v) t B →
              Rebuilt Δ (Let A v t) (B [ v ])
  letResult a x (fixed p) = fixed λ n → let′ (formation (forms a n)) (x n) (p n)
  letResult a x (sort k p) = sort k λ n → let′ (formation (forms a n)) (x n) (p n)

  equation : Change Γ Δ → In (env Γ) A B → ∀ n → In (env (Δ n)) A B
  equation c eq n rewrite unchanged c n = eq

  cast : Change Γ Δ → In (env Γ) A B → Rebuilt Δ t A → Rebuilt Δ B (U j) →
         Result (Rebuilt Δ t B)
  cast c eq (fixed p) b =
    ready (fixed λ n → convert (p n) (formation (forms b n)) (equation c eq n))
  -- formationOf inserts a conversion to U even when only formation is required.
  cast {B = U _} c eq (sort k p) _ = ready (sort k p)
  cast _ _ (sort _ _) _ = unavailable

rebuild : Change Γ Δ → Γ ⊢ t ∶ T → Result (Rebuilt Δ t T)
rebuild c (variable′ x) = ready (slot c x)
rebuild c (universe′ i) = ready (fixed λ _ → universe′ i)
rebuild c (product a b) =
  rebuild c a >>= λ a′ →
  rebuild (underParam c) b >>= λ b′ →
  ready (piType a′ b′)
rebuild c (lambda a b p) =
  rebuild c a >>= λ a′ →
  rebuild (underParam c) b >>= λ b′ →
  rebuild (underParam c) p >>= exact >>= λ p′ →
  ready (fixed λ n → lambda (formation (forms a′ n)) (formation (forms b′ n)) (p′ n))
rebuild c (apply′ f x) =
  rebuild c f >>= exact >>= λ f′ →
  rebuild c x >>= exact >>= λ x′ →
  ready (fixed λ n → apply′ (f′ n) (x′ n))
rebuild c (let′ a x p) =
  rebuild c a >>= λ a′ →
  rebuild c x >>= exact >>= λ x′ →
  rebuild (underLocal c) p >>= λ p′ →
  ready (letResult a′ x′ p′)
rebuild c (convert p b eq) =
  rebuild c p >>= λ p′ →
  rebuild c b >>= cast c eq p′

open import FunctionChecking using (module ReplayEvidence; yes; no; incomplete)
open import FunctionNormalization using (module WithBudget; bounded; NormalAt; Finished; complete; exhausted)
open ReplayEvidence.Interface using (contextOK; resultTerm)

record Uniform (Γ : Context) (T : Term) (f : Nat → Nat) (t : Nat → Term) : Set where
  constructor uniform
  field
    valid : ∀ n → Valid (param Γ (U n))
    typing : ∀ n → param Γ (U (f n)) ⊢ t n ∶ T
    value : Term
    typedValue : ∀ n → param Γ (U n) ⊢ value ∶ T
    agrees : ∀ n → In (assume (env Γ)) (t n) value
    finished : Finished (assume (env Γ)) value

private
  finish : ∀ {Γ T} (seed fuel : Nat) (f : Nat → Nat) (t : Nat → Term) → Valid Γ →
           (∀ n → param Γ (U (f n)) ⊢ t n ∶ T) →
           (∀ n → In (assume (env Γ)) (t n) (t seed)) →
           Result (Uniform Γ T f t)
  finish seed fuel f t g q eq with bounded fuel (param✓ g (universe′ (f seed))) (q seed)
  ... | exhausted _ = unfinished
  ... | complete a =
    rebuild carrier (NormalAt.proof a) >>= exact >>= λ v →
    ready (uniform (λ n → param✓ g (universe′ n)) q (NormalAt.value a) v
                   (λ n → trans (eq n) (NormalAt.agrees a)) (NormalAt.normalForm a))

-- One finite check supplies a candidate derivation. It cannot decide the open case.
replay : (seed fuel : Nat) → (Γ : Context) (T t : Term) → Result (Uniform Γ T (λ n → n) (λ _ → t))
replay seed fuel Γ T t with WithBudget.replay fuel (param Γ (U seed)) T t
... | no _ = unavailable
... | incomplete _ = unfinished
... | yes proof with contextOK proof
...   | param✓ g _ = rebuild carrier (resultTerm proof) >>= exact >>= λ q →
                      finish seed fuel (λ n → n) (λ _ → t) g q (λ _ → raw equal)

-- Both lets reduce to the same substitution, whatever the level of the alias.
bind : Term → Term → Nat → Term
bind v t n = Let (U n) v t

-- A shift of u never falls below its value at zero.
minimum : ∀ h n → L.value h 0 ≤ L.value h n
minimum L.bottom n = z≤
minimum L.uniform n = z≤
minimum (L.next h) n = s≤ (minimum h n)

-- At the seed, uniqueness forces the fixed contribution k below the carrier.
-- The symbolic maximum then reduces to the carrier level at every instance.
atCarrier : ∀ h → Δ (L.value h 0) ⊢ v ∶ U (L.value h 0) →
            Rebuilt Δ v (U (L.value h 0)) →
            Result (∀ n → Δ (L.value h n) ⊢ v ∶ U (L.value h n))
atCarrier h init (sort k p) = ready λ n →
  transport (L.absorbs (≤-trans lower (minimum h n))) (p (L.value h n))
  where
  lower : k ≤ L.value h 0
  lower = L.fromMax (universeInjective (expanded (unique (p (L.value h 0)) init)))
atCarrier h init (fixed _) = unavailable

replayAlias : ∀ h (fuel : Nat) (Γ : Context) (T v t : Term) →
              Result (Uniform Γ (T [ v ]) (L.value h) (λ n → bind v t (L.value h n)))
replayAlias h fuel Γ T v t with WithBudget.replay fuel (alias Γ v (L.value h 0)) T t
... | no _ = unavailable
... | incomplete _ = unfinished
... | yes proof with contextOK proof
...   | local✓ (param✓ g _) _ init =
  rebuild carrier init >>= atCarrier h init >>= λ value →
  rebuild aliased (resultTerm proof) >>= exact >>= λ q →
  finish 0 fuel (L.value h) (λ n → bind v t (L.value h n)) g
         (λ n → let′ (universe′ (L.value h n)) (value n) (q (L.value h n)))
         (λ n → trans (asEquation letR) (reverse (asEquation letR)))
