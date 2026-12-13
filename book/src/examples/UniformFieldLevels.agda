{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module UniformFieldLevels where

open import FunctionTerms
open import FunctionConversion using (U; Empty)
open import FunctionTyping using (Context; nil; param)
open import FunctionChecking using (Decide; yes; no; incomplete; module ReplayEvidence)
open import FunctionNormalization using (bounded; NormalAt; complete; exhausted; module WithBudget)
open import FamilyConstructors using (Result; ready; invalid; unfinished; unavailable; _>>=_; fromMaybe)
open import ConstructorScope using (smaller; suc-injective; module UniformLevelScope)
open import LevelModel using (_≤_; z≤; s≤; ≤-refl; max)

-- Normal levels over one parameter, after resolving the standard Nat constructors.
data Height : Set where
  bottom uniform : Height
  next : Height → Height

value : Height → Nat → Nat
value bottom n = 0
value uniform n = n
value (next h) n = suc (value h n)

Fits : Height → Height → Set
Fits h e = ∀ n → value h n ≤ value e n

absorbs : ∀ {i j} → i ≤ j → max i j ≡ j
absorbs z≤ = refl
absorbs (s≤ p) = cong suc (absorbs p)

fromMax : ∀ {i j} → max i j ≡ j → i ≤ j
fromMax {zero} _ = z≤
fromMax {suc i} {zero} ()
fromMax {suc i} {suc j} eq = s≤ (fromMax (suc-injective eq))

weaken : ∀ {m n} → m ≤ n → m ≤ suc n
weaken z≤ = z≤
weaken (s≤ p) = s≤ (weaken p)

data Origin (e : Height) : Set where
  fixed : (∀ n → value e n ≡ value e 0) → Origin e
  varying : Fits uniform e → Origin e

origin : ∀ e → Origin e
origin bottom = fixed (λ _ → refl)
origin uniform = varying ≤-refl
origin (next e) with origin e
... | fixed eq = fixed (λ n → cong suc (eq n))
... | varying p = varying (λ n → weaken (p n))

tooHigh : ∀ {m n} → suc m ≤ n → n ≡ m → Empty
tooHigh {zero} () refl
tooHigh {suc m} (s≤ p) refl = tooHigh p refl

aboveZero : ∀ {n} → suc n ≤ zero → Empty
aboveZero ()

-- A comparison either proves the bound for every argument or refutes it.
compare : ∀ h e → Decide (Fits h e)
compare bottom e = yes (λ n → z≤)
compare uniform e with origin e
... | varying p = yes p
... | fixed eq = no (λ p → tooHigh (p (suc (value e 0))) (eq (suc (value e 0))))
compare (next h) bottom = no (λ p → aboveZero (p 0))
compare (next h) uniform = no (λ p → aboveZero (p 0))
compare (next h) (next e) with compare h e
... | yes p = yes (λ n → s≤ (p n))
... | no reject = no (λ p → reject (λ n → pred (p n)))
  where
    pred : ∀ {m n} → suc m ≤ suc n → m ≤ n
    pred (s≤ q) = q

-- Earlier checks identify N, Z, S with the standard type, zero and successor.
-- Under u the next binder is len in the result, k in the More fields.
standard = param (param (param nil (U 0)) (var 0)) (Pi (var 1) (var 2))
shared = param standard (var 2)
withNat = param shared (var 3)

open ReplayEvidence.Interface using (contextOK; resultTerm)

normal : Nat → Context → Term → Term → Result Term
normal fuel ctx ty t with WithBudget.replay fuel ctx ty t
... | no _ = invalid
... | incomplete _ = unfinished
... | yes proof with bounded fuel (contextOK proof) (resultTerm proof)
...   | exhausted _ = unfinished
...   | complete nf = ready (NormalAt.value nf)

height : Term → Result Height
height (var 2) = ready bottom
height (var 0) = ready uniform
height (App (var 1) t) = height t >>= λ h → ready (next h)
height _ = unavailable

-- The term may mention the last binder before normalization.
underNat : Nat → Term → Result Height
underNat fuel t =
  normal fuel withNat (var 4) t >>= λ nf →
  fromMaybe (smaller 0 nf) >>= λ kept →
  normal fuel shared (var 3) kept >>= height

-- More (k : Nat) (A : U t) (rest : Tele p k), for the recorded split [u | len].
-- t and p are resolved in u,k. This template does not let p depend on A.
-- Once p converts to u, the tail has level e. No field level comes from a producer.
Storage : Height → Height → Set
Storage e t = ∀ n → max 0 (max (suc (value t n)) (value e n)) ≡ value e n

bound? : ∀ h e → Decide (∀ n → max (value h n) (value e n) ≡ value e n)
bound? h e with compare h e
... | yes p = yes (λ n → absorbs (p n))
... | no reject = no (λ fits → reject (λ n → fromMax (fits n)))

storage? : ∀ e t → Decide (Storage e t)
storage? e t = bound? (next t) e

record Checked : Set where
  constructor checked
  field
    result carrier : Height
    fits : Storage result carrier

more : Height → Height → Height → Result Checked
more e t uniform with storage? e t
... | yes p = ready (checked e t p)
... | no _ = invalid
more e t _ = invalid

check : Nat → Term → Term → Term → Result Checked
check fuel result carrier child =
  underNat fuel result >>= λ e →
  underNat fuel carrier >>= λ t →
  underNat fuel child >>= more e t

open UniformLevelScope
u = var 1
k = var 0
z = var 3

result-level : underNat 0 levelOfU ≡ ready (next uniform)
result-level = refl

levels : Result Checked → Result (List Height)
levels answer = answer >>= λ c → ready (Checked.result c ∷ Checked.carrier c ∷ [])

passes : levels (check 0 levelOfU u u) ≡ ready (next uniform ∷ uniform ∷ [])
passes = refl

index-in-result : check 0 levelOfIndex u u ≡ invalid
index-in-result = refl

field-at-k : check 0 levelOfU k u ≡ invalid
field-at-k = refl

-- Tele 0 k is small enough for S u, but changes the recorded parameter.
small-tail : check 0 levelOfU u z ≡ invalid
small-tail = refl

split-alone : more (next uniform) uniform bottom ≡ invalid
split-alone = refl

field-as-parameter : check 0 levelOfU u k ≡ invalid
field-as-parameter = refl

changed-parameter : check 0 levelOfU u levelOfU ≡ invalid
changed-parameter = refl

too-small : check 0 u u u ≡ invalid
too-small = refl

constant-fits : levels (check 0 levelOfU z u) ≡ ready (next uniform ∷ bottom ∷ [])
constant-fits = refl

constant-at-open-level : check 0 u z u ≡ invalid
constant-at-open-level = refl

no-fixed-bound : check 0 (App (var 2) z) u u ≡ invalid
no-fixed-bound = refl

field-too-high : check 0 levelOfU levelOfU u ≡ invalid
field-too-high = refl

level-is-a-type : check 0 levelOfU (var 4) u ≡ invalid
level-is-a-type = refl

discard = Lam (var 4) (var 5) (ren suc levelOfU)
discarded : check 1 (App discard (var 0)) u u ≡ check 0 levelOfU u u
discarded = refl

out-of-fuel : check 0 (App discard (var 0)) u u ≡ unfinished
out-of-fuel = refl

ill-typed-argument : check 1 (App discard (var 4)) u u ≡ invalid
ill-typed-argument = refl

-- Self stands for a checked application with the unchanged parameters.
-- A domain here cannot itself contain a recursive occurrence.
module TreeFields where
  data Plain : Set where
    nat : Plain
    sort : Height → Plain
    ref : Nat → Plain

  data Field : Set where
    ordinary : Plain → Field
    child : Field
    children : Plain → Field

  -- The nearest binder has index zero. Only a binder declared at a sort names a type.
  lookup : List Field → Nat → Result Height
  lookup (ordinary (sort h) ∷ _) zero = ready h
  lookup (_ ∷ rest) (suc i) = lookup rest i
  lookup _ _ = invalid

  levelOf : List Field → Plain → Result Height
  levelOf Γ nat = ready bottom
  levelOf Γ (sort h) = ready (next h)
  levelOf Γ (ref i) = lookup Γ i

  boundedAt : Height → Height → Result Height
  boundedAt e h with bound? h e
  ... | yes _ = ready h
  ... | no _ = invalid

  within : Height → List Field → Field → Result Height
  within e Γ (ordinary a) = levelOf Γ a >>= boundedAt e
  within e Γ child = ready e
  within e Γ (children a) = levelOf Γ a >>= boundedAt e >>= λ _ → ready e

  levelsIn : Height → List Field → List Field → Result (List Height)
  levelsIn e Γ [] = ready []
  levelsIn e Γ (f ∷ fs) = within e Γ f >>= λ h →
    levelsIn e (f ∷ Γ) fs >>= λ hs → ready (h ∷ hs)

  -- u : Nat, A : U u. Parameters do not count as stored fields.
  params = ordinary (sort uniform) ∷ ordinary nat ∷ []

  leaf : levelsIn uniform params (ordinary (ref 0) ∷ []) ≡ ready (uniform ∷ [])
  leaf = refl

  fork : levelsIn uniform params (child ∷ children (ref 1) ∷ []) ≡
         ready (uniform ∷ uniform ∷ [])
  fork = refl

  wide = child ∷ children (sort uniform) ∷ []

  too-wide : levelsIn uniform params wide ≡ invalid
  too-wide = refl

  raised : levelsIn (next uniform) params wide ≡ ready (next uniform ∷ next uniform ∷ [])
  raised = refl

  -- With only u uniform, the constructor stores B : U u, x : B and a branch B → Self.
  pack = ordinary (sort uniform) ∷ ordinary (ref 0) ∷ children (ref 1) ∷ []

  stored : levelsIn (next uniform) (ordinary nat ∷ []) pack ≡
           ready (next uniform ∷ uniform ∷ next uniform ∷ [])
  stored = refl

  storing-a-type : levelsIn uniform (ordinary nat ∷ []) pack ≡ invalid
  storing-a-type = refl

  separated : levelsIn (next (next uniform)) params (ordinary (ref 0) ∷ []) ≡ ready (uniform ∷ [])
  separated = refl

  value-as-type : levelsIn uniform params (ordinary (ref 0) ∷ children (ref 0) ∷ []) ≡ invalid
  value-as-type = refl

  outside : levelsIn uniform params (children (ref 2) ∷ []) ≡ invalid
  outside = refl
