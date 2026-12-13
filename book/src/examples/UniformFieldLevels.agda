{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module UniformFieldLevels where

open import FunctionTerms
open import FunctionConversion using (U; Empty)
open import FunctionTyping using (Context; nil; param)
open import FunctionChecking using (Decide; yes; no; incomplete; module ReplayEvidence)
open import FunctionNormalization using (termEq; bounded; NormalAt; complete; exhausted; module WithBudget)
open import FamilyConstructors using (agreement; Result; ready; invalid; unfinished; unavailable; _>>=_; fromMaybe)
open import ConstructorScope using (smaller; suc-injective; module UniformLevelScope)
open import LevelModel using (_≤_; z≤; s≤; ≤-refl; max)

-- Normal levels over one shared expression, with the standard Nat constructors resolved.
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

open ReplayEvidence.Interface using (contextOK; resultTerm)

normal : Nat → Context → Term → Term → Result Term
normal fuel ctx ty t with WithBudget.replay fuel ctx ty t
... | no _ = invalid
... | incomplete _ = unfinished
... | yes proof with bounded fuel (contextOK proof) (resultTerm proof)
...   | exhausted _ = unfinished
...   | complete nf = ready (NormalAt.value nf)

-- The successor slot i is followed by zero. The shared term is neutral.
atom : Nat → Term → Term → Result Height
atom i base t with termEq t (var (suc i)) | termEq t base
... | yes _ | _ = ready bottom
... | no _ | yes _ = ready uniform
... | no _ | no _ = unavailable

heightAt : Nat → Term → Term → Result Height
heightAt i base (App f a) with termEq f (var i)
... | yes _ = heightAt i base a >>= λ h → ready (next h)
... | no _ = atom i base (App f a)
heightAt i base t = atom i base t

-- The term may mention the last Nat binder before normalization.
dropLast : Nat → Context → Term → Term → Result Term
dropLast fuel Γ N t =
  normal fuel (param Γ N) (ren suc N) t >>= λ nf →
  fromMaybe (smaller 0 nf) >>= λ kept →
  normal fuel Γ N kept

underNat : Nat → Term → Result Height
underNat fuel t = dropLast fuel shared (var 3) t >>= heightAt 1 (var 0)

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

storeType : Height → Height → Result Checked
storeType e t with storage? e t
... | yes p = ready (checked e t p)
... | no _ = invalid

more : Height → Height → Height → Result Checked
more e t uniform = storeType e t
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

-- The level expression can be an application in the parameter context.
module TwoFlags where
  open import Agda.Builtin.Bool using (Bool; true; false)

  -- N, Z, S, Bool, F : Bool → Bool → N, left, right.
  flags = param standard (U 0)
  withF = param flags (Pi (var 0) (Pi (var 1) (var 5)))
  params = param (param withF (var 1)) (var 2)
  base = App (App (var 2) (var 1)) (var 0)

  -- In the extended scope the last binder is len for e, k for t.
  expression = ren suc base
  swapped = App (App (var 3) (var 1)) (var 2)
  raise = App (var 5)

  -- This template only takes tail arguments that are independent of A.
  fieldScope = param params (var 6)
  left = var 2
  right = var 1

  store : Term → Term → Term → Term → Result Checked
  store p q e t with agreement 2 1 (p ∷ q ∷ [])
  ... | 2 = heightAt 5 expression (ren suc e) >>= λ h →
            heightAt 5 expression t >>= storeType h
  ... | _ = invalid

  checkMore : Nat → Term → Term → Term → Term → Result Checked
  checkMore fuel e t p q =
    dropLast fuel params (var 6) e >>= λ result →
    normal fuel fieldScope (var 4) p >>= λ a →
    normal fuel fieldScope (var 4) q >>= λ b →
    normal fuel fieldScope (var 7) t >>= store a b result

  fields : Nat → Term → Term → Result Checked
  fields fuel e t = checkMore fuel e t left right

  good : levels (fields 0 (raise expression) expression) ≡ ready (next uniform ∷ uniform ∷ [])
  good = refl

  missing-successor : fields 0 expression expression ≡ invalid
  missing-successor = refl

  erased = Lam (var 7) (var 8) (ren suc expression)

  alias : fields 1 (raise expression) (App erased k) ≡ fields 0 (raise expression) expression
  alias = refl

  stalled : fields 0 (raise expression) (App erased k) ≡ unfinished
  stalled = refl

  bad-argument : fields 1 (raise expression) (App erased (var 1)) ≡ invalid
  bad-argument = refl

  escaping : fields 0 (raise k) expression ≡ invalid
  escaping = refl

  -- Constant result level S zero. Both flag orders give that level.
  fixedLevel = raise (var 6)
  same-flags : levels (fields 0 fixedLevel (var 6)) ≡ ready (next bottom ∷ bottom ∷ [])
  same-flags = refl

  exchanged : checkMore 0 fixedLevel (var 6) right left ≡ invalid
  exchanged = refl

  repeated : checkMore 0 fixedLevel (var 6) left left ≡ invalid
  repeated = refl

  -- F left left lies outside the storage comparison. The tail still fails.
  other = App (App (var 3) left) left
  wrong-tail : checkMore 0 (raise expression) other right left ≡ invalid
  wrong-tail = refl

  keepLeft = Lam (var 4) (var 5) (var 3)

  flag-alias : checkMore 1 (raise expression) expression (App keepLeft right) right ≡
               fields 0 (raise expression) expression
  flag-alias = refl

  flag-budget : checkMore 0 (raise expression) expression (App keepLeft right) right ≡ unfinished
  flag-budget = refl

  discarded-length : checkMore 1 (raise expression) expression (App keepLeft k) right ≡ invalid
  discarded-length = refl

  -- The same slot denotes len in the header and k in the constructor.
  two-scopes : fields 0 (raise k) k ≡ invalid
  two-scopes = refl

  different-base : fields 0 (raise expression) swapped ≡ unavailable
  different-base = refl

  depends-on-length : fields 0 (raise expression) k ≡ unavailable
  depends-on-length = refl

  no-length-bound : ∀ n → (∀ m → suc m ≤ n) → Empty
  no-length-bound n fits = tooHigh (fits n) refl

  first : Bool → Bool → Nat
  first false _ = 0
  first true  _ = 1

  reversed : (∀ (f : Bool → Bool → Nat) x y → suc (f y x) ≤ suc (f x y)) → Empty
  reversed fits with fits first false true
  ... | s≤ ()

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
