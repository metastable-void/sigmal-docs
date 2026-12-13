{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module UniformFieldLevels where

open import Agda.Builtin.Sigma using (Σ; _,_)
open import FunctionTerms
open import FunctionConversion using (U; Empty; Both; both)
open import LocalDefinitions using (In; substIn; trans; reverse)
open import FunctionTyping using (Context; nil; param; env; _⊢_∶_; Assigns; substitute)
open import FunctionChecking using (Decide; yes; no; incomplete; module ReplayEvidence; module Rules)
open import FunctionNormalization using (termEq; bounded; NormalAt; Finished; sameNormal; complete; exhausted; module WithBudget)
open import FamilyConstructors using (agreement; Result; ready; invalid; unfinished; unavailable; _>>=_; fromMaybe)
open import ConstructorScope using (smaller; suc-injective; module UniformLevelScope)
open import LevelModel using (_≤_; z≤; s≤; ≤-refl; ≤-trans; max; weaken)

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

-- A completed run returns a typed input, its conversion and a normal result.
completed : ∀ fuel Γ T t {v} → normal fuel Γ T t ≡ ready v →
            Both (Γ ⊢ t ∶ T) (Both (In (env Γ) t v) (Finished (env Γ) v))
completed fuel Γ T t with WithBudget.replay fuel Γ T t
... | no _ = λ ()
... | incomplete _ = λ ()
... | yes proof with bounded fuel (contextOK proof) (resultTerm proof)
...   | exhausted _ = λ ()
...   | complete nf = λ { refl → both (resultTerm proof)
                            (both (NormalAt.agrees nf) (NormalAt.normalForm nf)) }

-- Substitution preserves typing and conversion. The image may reduce further.
transferResult : ∀ fuel Γ T t {v Δ σ} → Assigns Γ Δ σ → normal fuel Γ T t ≡ ready v →
                 Both (Δ ⊢ sub σ t ∶ sub σ T) (In (env Δ) (sub σ t) (sub σ v))
transferResult fuel Γ T t {σ = σ} m done with completed fuel Γ T t done
... | both p (both eq _) = both (substitute m p) (substIn σ (Assigns.equations m) eq)

-- A normal form of the substituted result must agree with fresh replay.
sameImage : ∀ {Γ Δ σ T t v u w} k i → Assigns Γ Δ σ →
            normal k Γ T t ≡ ready v → normal i Δ (sub σ T) (sub σ t) ≡ ready u →
            In (env Δ) (sub σ v) w → Finished (env Δ) w → u ≡ w
sameImage {Γ} {Δ} {σ} {T} {t} k i m done again q g
  with transferResult k Γ T t m done | completed i Δ (sub σ T) (sub σ t) again
... | both _ eq | both _ (both p f) = sameNormal f g (trans (reverse p) (trans eq q))

-- The successor slot i is followed by zero. The shared term is neutral.
encode : Nat → Term → Height → Term
encode i base bottom = var (suc i)
encode i base uniform = base
encode i base (next h) = App (var i) (encode i base h)

-- Every successful reading reconstructs its entire input, including the atom.
Reading : Nat → Term → Term → Set
Reading i base t = Σ Height (λ h → t ≡ encode i base h)

atom : ∀ i base t → Result (Reading i base t)
atom i base t with termEq t (var (suc i)) | termEq t base
... | yes z | _ = ready (bottom , z)
... | no _ | yes b = ready (uniform , b)
... | no _ | no _ = unavailable

decode : ∀ i base t → Result (Reading i base t)
decode i base (App f a) with termEq f (var i)
... | yes eq = decode i base a >>= λ { (h , p) → ready (next h , cong₂ App eq p) }
... | no _ = atom i base (App f a)
decode i base t = atom i base t

heightAt : Nat → Term → Term → Result Height
heightAt i base t = decode i base t >>= λ { (h , _) → ready h }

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

  data Input : Set where forward backward index : Input

  read : (Bool → Bool → Nat) → Bool → Bool → Nat → Input → Nat
  read f x y j forward = f x y
  read f x y j backward = f y x
  read f x y j index = j

  -- For standard Bool every assignment occurs at left = false, right = true.
  table : (Input → Nat) → Bool → Bool → Nat
  table ρ false _ = ρ forward
  table ρ true  _ = ρ backward

  realize : ∀ ρ i → read (table ρ) false true (ρ index) i ≡ ρ i
  realize ρ forward = refl
  realize ρ backward = refl
  realize ρ index = refl

  Within : Height → Height → Input → Set
  Within e t b = ∀ f x y j → suc (value t (read f x y j b)) ≤ value e (f x y)

  assign : ∀ {e t} b → Within e t b → ∀ ρ → suc (value t (ρ b)) ≤ value e (ρ forward)
  assign b fits ρ with fits (table ρ) false true (ρ index)
  ... | p rewrite realize ρ b = p

  diagonal : ∀ {e t} b → Within e t b → Fits (next t) e
  diagonal b fits n = assign b fits (λ _ → n)

  -- Make the field's input as large as the declared level at zero.
  witness : Height → Input → Nat
  witness e forward = 0
  witness e _ = value e 0

  separate : ∀ {e t} b → witness e b ≡ value e 0 → Fits uniform t → Within e t b → Empty
  separate {e} b different grows fits with assign b fits (witness e)
  ... | p rewrite different = tooHigh (≤-trans (s≤ (grows (value e 0))) p) refl

  across : ∀ e t b → Decide (Within e t b)
  across e t b with compare (next t) e
  ... | no reject = no (λ fits → reject (diagonal b fits))
  ... | yes fits with origin t | b
  ...   | fixed stable | c = yes fixed-carrier
    where
      fixed-carrier : Within e t c
      fixed-carrier f x y j with fits (f x y)
      ... | p rewrite stable (read f x y j c) | stable (f x y) = p
  ...   | varying _ | forward = yes (λ f x y _ → fits (f x y))
  ...   | varying grows | backward = no (separate backward refl grows)
  ...   | varying grows | index = no (separate index refl grows)

  compareAt : Height → Input → Height → Result Checked
  compareAt e b t with across e t b
  ... | no _ = invalid
  ... | yes fits = ready (checked e t (λ n → absorbs (diagonal b fits n)))

  argument : Input → Term
  argument forward = expression
  argument backward = swapped
  argument index = k

  storage : Height → Term → List Input → Result Checked
  storage _ _ [] = unavailable
  storage h t (b ∷ bs) with heightAt 5 (argument b) t
  ... | unavailable = storage h t bs
  ... | r = r >>= compareAt h b

  store : Term → Term → Term → Term → Result Checked
  store p q e t with agreement 2 1 (p ∷ q ∷ [])
  ... | 2 = heightAt 5 expression (ren suc e) >>= λ h →
            storage h t (forward ∷ backward ∷ index ∷ [])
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

  different-base : fields 0 (raise expression) swapped ≡ invalid
  different-base = refl

  depends-on-length : fields 0 (raise expression) k ≡ invalid
  depends-on-length = refl

  slack : fields 0 (raise (raise expression)) swapped ≡ invalid
  slack = refl

  unsupported : fields 0 (raise expression) other ≡ unavailable
  unsupported = refl

  flip = Lam (var 4) (Pi (var 5) (var 9))
             (Lam (var 5) (var 9) (App (App (var 5) (var 0)) (var 1)))

  normalized : fields 2 (raise expression) (App (App flip right) left) ≡
               fields 0 (raise expression) expression
  normalized = refl

  normalized-swap : fields 2 (raise expression) (App (App flip left) right) ≡ invalid
  normalized-swap = refl

-- Self assumes the parameter check under all the function binders.
-- Domains are nonrecursive, and their levels can depend only on the outer u.
module TreeFields where
  data Plain : Set where
    nat : Plain
    sort : Height → Plain
    -- In applied the argument has already checked, and the result level ignores it.
    path applied : Nat → List Nat → Plain

  pattern ref i = path i []

  data Field : Set where
    ordinary : Plain → Field
    family : Plain → Height → Field  -- A → U h
    children : List Plain → Field
    row : List Field → Field

  -- Context slots count from the nearest binder. Record slots count from
  -- the first field after resolving keys against this particular row.
  lookup : List Field → Nat → Result Field
  lookup (f ∷ _) zero = ready f
  lookup (_ ∷ rest) (suc i) = lookup rest i
  lookup _ _ = invalid

  -- Only the outer u occurs in a Height, so no row binder needs substitution.
  project : List Nat → Field → Result Field
  project [] f = ready f
  project (i ∷ is) (row fs) = lookup fs i >>= project is
  project _ _ = invalid

  levelOf : List Field → Plain → Result Height
  levelOf Γ nat = ready bottom
  levelOf Γ (sort h) = ready (next h)
  levelOf Γ (path i is) = lookup Γ i >>= project is >>= λ where
    (ordinary (sort h)) → ready h
    _ → invalid
  levelOf Γ (applied i is) = lookup Γ i >>= project is >>= λ where
    (family _ h) → ready h
    _ → invalid

  boundedAt : ∀ e h → Result (∀ n → max (value h n) (value e n) ≡ value e n)
  boundedAt e h with bound? h e
  ... | yes p = ready p
  ... | no _ = invalid

  addDomain : Nat → Result Nat → Result Nat
  addDomain h tail = tail >>= λ i → ready (max h i)

  -- The last codomain is the recursive child, at the family's level.
  productLevel : Height → List Field → List Plain → Nat → Result Nat
  productLevel e Γ [] n = ready (value e n)
  productLevel e Γ (a ∷ ds) n = levelOf Γ a >>= λ h →
    addDomain (value h n) (productLevel e (ordinary a ∷ Γ) ds n)

  domains : ∀ e Γ ds → Result (∀ n → productLevel e Γ ds n ≡ ready (value e n))
  domains e Γ [] = ready (λ n → refl)
  domains e Γ (a ∷ ds) with levelOf Γ a
  ... | invalid = invalid
  ... | unavailable = unavailable
  ... | unfinished = unfinished
  ... | ready h = boundedAt e h >>= λ p →
    domains e (ordinary a ∷ Γ) ds >>= λ rest → ready λ n →
      cong (addDomain (value h n)) (rest n) ∙ cong ready (p n)

  -- Keep the level of a record even when its maximum is not a single Height.
  data Level : Set where
    at : Height → Level
    together : Level → Level → Level

  eval : Level → Nat → Nat
  eval (at h) = value h
  eval (together a b) n = max (eval a n) (eval b n)

  maximum : List Level → Level
  maximum [] = at bottom
  maximum (h ∷ hs) = together h (maximum hs)

  join : ∀ {i j k} → i ≤ k → j ≤ k → max i j ≤ k
  join z≤ q = q
  join (s≤ p) z≤ = s≤ p
  join (s≤ p) (s≤ q) = s≤ (join p q)

  split : ∀ i j {k} → max i j ≤ k → Both (i ≤ k) (j ≤ k)
  split zero j p = both z≤ p
  split (suc i) zero p = both p z≤
  split (suc i) (suc j) (s≤ p) with split i j p
  ... | both l r = both (s≤ l) (s≤ r)

  fits : ∀ h e → Decide (∀ n → eval h n ≤ value e n)
  fits (at h) e = compare h e
  fits (together a b) e with fits a e | fits b e
  ... | yes p | yes q = yes (λ n → join (p n) (q n))
  ... | no reject | _ = no (λ bound → reject (λ n →
    Rules.left (split (eval a n) (eval b n) (bound n))))
  ... | yes _ | no reject = no (λ bound → reject (λ n →
    Rules.right (split (eval a n) (eval b n) (bound n))))

  -- Keys and self applications have been checked. A record binds one value
  -- in the enclosing telescope.
  mutual
    fieldLevel : Height → List Field → Field → Result Level
    fieldLevel e Γ (ordinary a) = levelOf Γ a >>= λ h → ready (at h)
    fieldLevel e Γ (family a h) = levelOf Γ a >>= λ d → ready (together (at d) (at (next h)))
    fieldLevel e Γ (children ds) = domains e Γ ds >>= λ _ → ready (at e)
    fieldLevel e Γ (row fs) = fieldLevels e Γ fs >>= λ hs → ready (maximum hs)

    fieldLevels : Height → List Field → List Field → Result (List Level)
    fieldLevels e Γ [] = ready []
    fieldLevels e Γ (f ∷ fs) = fieldLevel e Γ f >>= λ h →
      fieldLevels e (f ∷ Γ) fs >>= λ hs → ready (h ∷ hs)

  require : Height → Level → Result Level
  require e h with fits h e
  ... | yes _ = ready h
  ... | no _ = invalid

  within : Height → List Field → Field → Result Level
  within e Γ f = fieldLevel e Γ f >>= require e

  levelsIn : Height → List Field → List Field → Result (List Level)
  levelsIn e Γ fs = fieldLevels e Γ fs >>= λ hs → require e (maximum hs) >>= λ _ → ready hs

  -- u : Nat, A : U u. Parameters do not count as stored fields.
  params = ordinary (sort uniform) ∷ ordinary nat ∷ []

  leaf : levelsIn uniform params (ordinary (ref 0) ∷ []) ≡ ready (at uniform ∷ [])
  leaf = refl

  fork : levelsIn uniform params (children [] ∷ children (ref 1 ∷ []) ∷ []) ≡
         ready (at uniform ∷ at uniform ∷ [])
  fork = refl

  wide = children [] ∷ children (sort uniform ∷ []) ∷ []

  too-wide : levelsIn uniform params wide ≡ invalid
  too-wide = refl

  raised : levelsIn (next uniform) params wide ≡ ready (at (next uniform) ∷ at (next uniform) ∷ [])
  raised = refl

  -- With only u uniform, the constructor stores B : U u, x : B and a branch B → Self.
  pack = ordinary (sort uniform) ∷ ordinary (ref 0) ∷ children (ref 1 ∷ []) ∷ []

  stored : levelsIn (next uniform) (ordinary nat ∷ []) pack ≡
           ready (at (next uniform) ∷ at uniform ∷ at (next uniform) ∷ [])
  stored = refl

  storing-a-type : levelsIn uniform (ordinary nat ∷ []) pack ≡ invalid
  storing-a-type = refl

  separated : levelsIn (next (next uniform)) params (ordinary (ref 0) ∷ []) ≡ ready (at uniform ∷ [])
  separated = refl

  value-as-type : levelsIn uniform params (ordinary (ref 0) ∷ children (ref 0 ∷ []) ∷ []) ≡ invalid
  value-as-type = refl

  outside : levelsIn uniform params (children (ref 2 ∷ []) ∷ []) ≡ invalid
  outside = refl

  -- (B : U u) → (x : B) → Self, with just u in the parameter context.
  byType = children (sort uniform ∷ ref 0 ∷ [])
  onlyU = ordinary nat ∷ []

  dependent : levelsIn (next uniform) onlyU (byType ∷ []) ≡ ready (at (next uniform) ∷ [])
  dependent = refl

  wide-domain : levelsIn uniform onlyU (byType ∷ []) ≡ invalid
  wide-domain = refl

  -- A third domain can use B at index one, but x at index zero is a value.
  third : Nat → Field
  third i = children (sort uniform ∷ ref 0 ∷ ref i ∷ [])

  earlier-type : within (next uniform) onlyU (third 1) ≡ ready (at (next uniform))
  earlier-type = refl

  value-as-domain : within (next uniform) onlyU (third 0) ≡ invalid
  value-as-domain = refl

  later = children (nat ∷ sort uniform ∷ [])

  late-level : within uniform onlyU later ≡ invalid
  late-level = refl

  late-level-raised : within (next uniform) onlyU later ≡ ready (at (next uniform))
  late-level-raised = refl

  shifted : within uniform params (children (nat ∷ ref 1 ∷ [])) ≡ ready (at uniform)
  shifted = refl

  unshifted : within uniform params (children (nat ∷ ref 0 ∷ [])) ≡ invalid
  unshifted = refl

  -- After the field, index one again names A. The inner B is out of scope.
  outer-type : levelsIn (next uniform) params (byType ∷ ordinary (ref 1) ∷ []) ≡
               ready (at (next uniform) ∷ at uniform ∷ [])
  outer-type = refl

  escaped-domain : levelsIn (next uniform) onlyU (byType ∷ ordinary (ref 2) ∷ []) ≡ invalid
  escaped-domain = refl

  field-as-type : levelsIn (next uniform) params (byType ∷ ordinary (ref 0) ∷ []) ≡ invalid
  field-as-type = refl

  -- For (v : Nat) → (B : U v) → Self, take v equal to the proposed finite bound.
  local-level : ∀ e → (∀ v → max (suc v) e ≡ e) → Empty
  local-level e fits = tooHigh (fromMax {suc e} (fits e)) refl

  measured : Height → List Field → Field → Nat → Result Nat
  measured e Γ f n = within e Γ f >>= λ h → ready (eval h n)

  record-child : ∀ n → measured (next uniform) onlyU (row pack) n ≡ ready (suc n)
  record-child n rewrite LevelModel.max-successor n | absorbs (≤-refl n) = refl

  record-too-large : within uniform onlyU (row pack) ≡ invalid
  record-too-large = refl

  oversized-sibling : within uniform onlyU (row (children [] ∷ ordinary (sort uniform) ∷ [])) ≡ invalid
  oversized-sibling = refl

  mixed = row (ordinary (ref 0) ∷ ordinary (sort bottom) ∷ [])

  mixed-level : ∀ n → measured (next uniform) params mixed n ≡ ready (max n 1)
  mixed-level n = refl

  mixed-at-zero : within uniform params mixed ≡ invalid
  mixed-at-zero = refl

  mixed-at-two : within (next bottom) params mixed ≡ invalid
  mixed-at-two = refl

  -- No single constant or shift of u has both of these values.
  needs-max : ∀ h → (∀ n → value h n ≡ max n 1) → Empty
  needs-max bottom eq with eq 0
  ... | ()
  needs-max uniform eq with eq 0
  ... | ()
  needs-max (next h) eq with origin h
  ... | varying p = tooHigh (s≤ (p 2)) (eq 2)
  ... | fixed same with sym (eq 2) ∙ (cong suc (same 2) ∙ eq 0)
  ...   | ()

  empty-row : within bottom params (row []) ≡ ready (at bottom)
  empty-row = refl

  -- The inner record sees B. After it, ref 1 still names B and ref 0 names the record.
  innerRow = row (ordinary (ref 0) ∷ children (ref 1 ∷ []) ∷ [])
  nested : Nat → Field
  nested i = row (ordinary (sort uniform) ∷ innerRow ∷ ordinary (ref i) ∷ [])

  nested-level : measured (next uniform) onlyU (nested 1) 3 ≡ ready 4
  nested-level = refl

  record-as-type : within (next uniform) onlyU (nested 0) ≡ invalid
  record-as-type = refl

  escaped-field : within (next uniform) onlyU (row (row pack ∷ ordinary (ref 2) ∷ [])) ≡ invalid
  escaped-field = refl

  -- r : { B : U u }, x : r.B, choose : r.B → Self.
  carrier = row (ordinary (sort uniform) ∷ [])
  projected : Nat → Plain
  projected i = path i (0 ∷ [])
  separate : Nat → List Field
  separate i = carrier ∷ ordinary (projected 0) ∷ children (projected i ∷ []) ∷ []

  field-levels : levelsIn (next uniform) onlyU (separate 1) ≡
    ready (maximum (at (next uniform) ∷ []) ∷ at uniform ∷ at (next uniform) ∷ [])
  field-levels = refl

  wrong-receiver : levelsIn (next uniform) onlyU (separate 0) ≡ invalid
  wrong-receiver = refl

  receiver-too-large : levelsIn uniform onlyU (separate 1) ≡ invalid
  receiver-too-large = refl

  -- pack stores B, x and choose. Only B names a type.
  value-field : levelOf (row pack ∷ onlyU) (path 0 (1 ∷ [])) ≡ invalid
  value-field = refl

  past-end : levelOf (carrier ∷ onlyU) (path 0 (1 ∷ [])) ≡ invalid
  past-end = refl

  nested-carrier : levelOf (row (ordinary nat ∷ carrier ∷ []) ∷ onlyU)
                           (path 0 (1 ∷ 0 ∷ [])) ≡ ready uniform
  nested-carrier = refl

  as-parameter : levelsIn uniform (carrier ∷ onlyU)
                    (ordinary (projected 0) ∷ children (projected 1 ∷ []) ∷ []) ≡
                 ready (at uniform ∷ at uniform ∷ [])
  as-parameter = refl

  past-sort : levelOf (carrier ∷ onlyU) (path 0 (0 ∷ 0 ∷ [])) ≡ invalid
  past-sort = refl

  -- r is a parameter. Its first type lives at S u and its second at zero.
  twoTypes = row (ordinary (sort (next uniform)) ∷ ordinary (sort bottom) ∷ []) ∷ onlyU

  second-type : levelOf twoTypes (path 0 (1 ∷ [])) ≡ ready bottom
  second-type = refl

  high-element : within uniform twoTypes (ordinary (projected 0)) ≡ invalid
  high-element = refl

  high-domain : within uniform twoTypes (children (projected 0 ∷ [])) ≡ invalid
  high-domain = refl

  -- After x and the first function argument, r has moved two slots.
  twice : Nat → List Field
  twice i = ordinary (projected 0) ∷ children (projected 1 ∷ projected i ∷ []) ∷ []

  raised-both : levelsIn (next uniform) twoTypes (twice 2) ≡
                ready (at (next uniform) ∷ at (next uniform) ∷ [])
  raised-both = refl

  misses-shift : levelsIn (next uniform) twoTypes (twice 1) ≡ invalid
  misses-shift = refl

  -- r : { Shape : U u, P : Shape → U u }, s : r.Shape, x : r.P s, choose : r.P s → Self.
  container = row (ordinary (sort uniform) ∷ family (ref 0) uniform ∷ [])
  position : Nat → Plain
  position i = applied i (1 ∷ [])
  branch = ordinary (projected 0) ∷ ordinary (position 1) ∷ children (position 2 ∷ []) ∷ []

  shared-family : levelsIn uniform (container ∷ onlyU) branch ≡
                  ready (at uniform ∷ at uniform ∷ at uniform ∷ [])
  shared-family = refl

  stored-family : levelsIn uniform onlyU (container ∷ branch) ≡ invalid
  stored-family = refl

  raised-family : ∀ n → measured (next uniform) onlyU (row (container ∷ branch)) n ≡ ready (suc n)
  raised-family n rewrite LevelModel.max-successor n | absorbs (≤-refl n)
                      | LevelModel.max-successor n | absorbs (≤-refl n) = refl

  bare-family : levelOf (container ∷ onlyU) (path 0 (1 ∷ [])) ≡ invalid
  bare-family = refl

  applied-type : levelOf (container ∷ onlyU) (applied 0 (0 ∷ [])) ≡ invalid
  applied-type = refl

  -- F : Nat → U u needs S u even when its domain lives at zero.
  small-domain : within uniform onlyU (family nat uniform) ≡ invalid
  small-domain = refl

  large-domain : within (next uniform) onlyU (family (sort (next uniform)) bottom) ≡ invalid
  large-domain = refl

  small-result : levelOf (family (sort (next uniform)) bottom ∷ onlyU) (applied 0 []) ≡ ready bottom
  small-result = refl

  high-result : within uniform (family nat (next uniform) ∷ onlyU) (ordinary (applied 0 [])) ≡ invalid
  high-result = refl
