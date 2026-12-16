{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module InitializerScope where

open import FamilyConstructors using (Result; ready; unavailable; invalid; unfinished; _>>=_)
open import Agda.Builtin.Bool using (true; false)
open import Agda.Builtin.Maybe using (just; nothing)
open import RawTerms true
open import Agda.Builtin.Sigma using (_,_)
open import RawEquality true using (yes; no; incomplete)
open import RawConversion true using (both; Empty; stop)
open import RecordHeads using (sort; fixed)
import NestedHeads as Heads
open import RecordSource using (Partial; here; push; lift; instantiate; arguments; nextDomain;
  Mark; target; emptyRef; unmarked; emptyField; namedEmpty; Aliases; extend; current; entry; caller;
  build; inline; search; Expression; atom; call; projected; supplied; scoped; Nested;
  run; prefix; elaborate; emptyCall; EmptyForm; asType; asValue;
  blank; emptyAt; emptyArgument; expectedField; initializers; laterDomain; Entries; consEntry)
import RecordSource as Source
open import NestedChecking using (module Run; argumentBy; byKey; callParts;
  module Applied; module RecordRules)
open import NestedTransport using (substitute; initializer)
open import NestedTyping using (Valid; local✓; convert; _⊢_∶_; unique; productParts; Formed;
  emptyRow; table′; literal′; complete; self)
open import NestedReduction using (validType)
open import RawChecking true using (module Model)
open import RawTyping true using (env; Context; local)
open import RawDefinitions true using (asRenaming)

-- Compare two readings of the same source. The later one may itself
-- skip slots when we are looking ahead into a nested record.
data Restores {A : Set} (back : A → A) : Result A → Result A → Set where
  missing : ∀ {x} → Restores back x unavailable
  kept : ∀ y → Restores back (ready (back y)) (ready y)

RestoresSlots : Ren → Partial → Partial → Set
RestoresSlots ρ σ τ = ∀ i → Restores (ren ρ) (τ i) (σ i)

start : RestoresSlots (λ i → i) here here
start i = kept (var i)

-- Both readings enter a binder in the initializer.
under : ∀ {ρ σ τ} d → RestoresSlots ρ σ τ → RestoresSlots (liftR d ρ) (lift d σ) (lift d τ)
under outer ok i = ok i
under inner ok zero = kept (var zero)
under {ρ} {σ} {τ} inner ok (suc i) with σ i | τ i | ok i
... | unavailable | _ | missing = missing
... | ready _ | _ | kept t rewrite sym (renWeaken ρ t) = kept (ren suc t)

-- Only the later reading binds the field that we skip.
skip : ∀ {ρ σ τ} → RestoresSlots ρ σ τ →
       RestoresSlots (λ i → suc (ρ i)) (push unavailable σ) (lift inner τ)
skip ok zero = missing
skip {ρ} {σ} {τ} ok (suc i) with σ i | τ i | ok i
... | unavailable | _ | missing = missing
... | ready _ | _ | kept t rewrite renRen suc ρ _ (λ i → refl) t = kept t

mutual
  term : ∀ {ρ σ τ} → RestoresSlots ρ σ τ →
         ∀ t → Restores (ren ρ) (instantiate τ t) (instantiate σ t)
  term ok (var i) = ok i
  term {σ = σ} {τ} ok (node f ts) with arguments σ ts | arguments τ ts | fields ok ts
  ... | unavailable | _ | missing = missing
  ... | ready _ | _ | kept us = kept (node f us)

  fields : ∀ {ρ σ τ ds} → RestoresSlots ρ σ τ →
           (ts : Fields ds) → Restores (renFields ρ) (arguments τ ts) (arguments σ ts)
  fields ok end = kept end
  fields {σ = σ} {τ} ok (_▹_ {d} t ts)
    with instantiate (lift d σ) t | instantiate (lift d τ) t | term (under d ok) t
       | arguments σ ts | arguments τ ts | fields ok ts
  ... | unavailable | _ | missing | _ | _ | _ = missing
  ... | ready _ | _ | kept _ | unavailable | _ | missing = missing
  ... | ready _ | _ | kept u | ready _ | _ | kept us = kept (u ▹ us)

-- Conversely, if we start with a term from the smaller scope and put
-- the skipped slots back, the lookup must return that term.
ReadsSlots : Ren → Partial → Set
ReadsSlots ρ σ = ∀ i → σ (ρ i) ≡ ready (var i)

read-start : ReadsSlots (λ i → i) here
read-start i = refl

read-skip : ∀ {ρ σ} → ReadsSlots ρ σ → ReadsSlots (λ i → suc (ρ i)) (push unavailable σ)
read-skip ok i = ok i

read-under : ∀ {ρ σ} d → ReadsSlots ρ σ → ReadsSlots (liftR d ρ) (lift d σ)
read-under outer ok i = ok i
read-under inner ok zero = refl
read-under inner ok (suc i) rewrite ok i = refl

mutual
  read-term : ∀ {ρ σ} → ReadsSlots ρ σ →
              ∀ t → instantiate σ (ren ρ t) ≡ ready t
  read-term ok (var i) = ok i
  read-term {ρ} {σ} ok (node f ts) rewrite read-fields {ρ} {σ} ok ts = refl

  read-fields : ∀ {ρ σ ds} → ReadsSlots ρ σ →
                (ts : Fields ds) → arguments σ (renFields ρ ts) ≡ ready ts
  read-fields ok end = refl
  read-fields {ρ} {σ} ok (_▹_ {d} t ts)
    rewrite read-term {liftR d ρ} {lift d σ} (read-under {ρ} {σ} d ok) t
          | read-fields {ρ} {σ} ok ts = refl

unchanged : ∀ t → ren (λ i → i) t ≡ t
unchanged t = sym (asRenaming (λ i → i) t) ∙ subId var (λ _ → refl) t

-- In a full reading every variable keeps its index. Specializing term
-- to that reading recovers the original syntax of any successful lookup.
original : ∀ {ρ σ τ} → RestoresSlots ρ σ τ → ReadsSlots (λ i → i) τ →
           ∀ t → Restores (ren ρ) (ready t) (instantiate σ t)
original {τ = τ} ok full t with term ok t
... | p rewrite sym (cong (instantiate τ) (unchanged t)) | read-term {λ i → i} {τ} full t = p

-- Start a new search even when this reading already skipped outer
-- fields. The available slots agree with themselves.
restart : ∀ {ρ σ τ} → RestoresSlots ρ σ τ → RestoresSlots (λ i → i) σ σ
restart {σ = σ} {τ} ok i with σ i | τ i | ok i
... | unavailable | _ | missing = missing
... | ready _ | _ | kept u = identical u (unchanged u)
  where
    identical : ∀ t {u} → ren (λ j → j) t ≡ u → Restores (ren (λ j → j)) (ready u) (ready t)
    identical t refl = kept t

-- Substitute just the intervening local definitions, newest first.
-- A term that was in scope before these definitions stays unchanged.
data Later (Γ : Context) : Context → Ren → Sub → Set where
  initial : Later Γ Γ (λ i → i) var
  more : ∀ {Δ ρ θ A v} → Later Γ Δ ρ θ →
         Later Γ (local Δ A v) (λ i → suc (ρ i)) (consSub (sub θ v) θ)

undo : ∀ {Γ Δ ρ θ} → Later Γ Δ ρ θ → ∀ i → θ (ρ i) ≡ var i
undo initial i = refl
undo (more m) i = undo m i

at-slot : ∀ θ v i → sub θ (single v i) ≡ consSub (sub θ v) θ i
at-slot θ v zero = refl
at-slot θ v (suc i) = refl

collapse : ∀ {Γ Δ ρ θ t T} → Later Γ Δ ρ θ → Valid Δ →
           Δ ⊢ t ∶ T → Γ ⊢ sub θ t ∶ sub θ T
collapse {t = t} {T} initial _ p rewrite subId var (λ i → refl) t | subId var (λ i → refl) T = p
collapse {t = t} {T} (more {θ = θ} {v = v} m) (local✓ d _ x) p
  with collapse m d (substitute (initializer d x) p)
... | q rewrite subSub θ (single v) (consSub (sub θ v) θ) (at-slot θ v) t
              | subSub θ (single v) (consSub (sub θ v) θ) (at-slot θ v) T = q

-- A marked name expands to the original initializer or to one of the
-- two readings of &{}. The mark alone never picks a reading.
data Meaning (v : Term) : Mark → Term → Set where
  same : Meaning v target v
  isBlank : ∀ c → Meaning v emptyRef (blank c)
  unknown : ∀ {t} → Meaning v unmarked t

Known : Sub → Partial → Aliases → Term → Set
Known θ τ aliases v = ∀ j {x} → τ j ≡ ready x → Meaning v (aliases j) (sub θ x)

data Site (Γ Δ : Context) (σ τ : Partial) (aliases : Aliases) (v : Term) : Set where
  site : ∀ {ρ θ} → Later Γ Δ ρ θ → RestoresSlots ρ σ τ → Known θ τ aliases v →
         Site Γ Δ σ τ aliases v

first : ∀ {Γ ρ σ τ A v} → RestoresSlots ρ σ τ →
        Site Γ (local Γ A v) (push unavailable σ) (lift inner σ) current v
first {σ = σ} {v = v} ok = site (more initial) (skip (restart ok)) start′
  where
    start′ : Known (consSub (sub var v) var) (lift inner σ) current v
    start′ zero refl rewrite subId var (λ _ → refl) v = same
    start′ (suc _) _ = unknown

reference : ∀ {Δ θ τ aliases v b t} {d : Valid Δ} → Known θ τ aliases v →
            ∀ e exp → entry τ b d e exp ≡ ready t →
            Meaning v (extend aliases e 0) (sub θ t)
reference k (build (atom (var j))) _ = k j
reference k (build (atom (node _ _))) _ _ = unknown
reference k (build (call _ _)) _ _ = unknown
reference k (build (projected _ _)) _ _ = unknown
reference k (build (emptyCall _)) _ _ = unknown
reference k (build (supplied _ _)) _ _ = unknown
reference k (build (scoped _)) _ _ = unknown
reference k (inline _) _ _ = unknown
reference k emptyField (ready nothing) refl = isBlank asValue
reference {b = b} {d = d} k emptyField (ready (just A)) q with emptyAt b d A | q
... | ready asType | refl = isBlank asType
... | ready asValue | refl = isBlank asValue

next : ∀ {Γ Δ σ τ aliases A v b t} (d : Valid Δ) → Site Γ Δ σ τ aliases v →
       ∀ e exp → entry τ b d e exp ≡ ready t →
       Site Γ (local Δ A t) (push unavailable σ) (lift inner τ) (extend aliases e) v
next {τ = τ} {aliases} {v = v} {b} {t} d (site {θ = θ} m ok k) e exp eq =
  site (more m) (skip ok) after
  where
    after : Known (consSub (sub θ t) θ) (lift inner τ) (extend aliases e) v
    after zero refl = reference {b = b} {d = d} k e exp eq
    after (suc j) q with τ j in lookup | q
    ... | ready x | refl rewrite subRen (consSub (sub θ t) θ) suc θ (λ _ → refl) x = k j lookup

absurd : ∀ {A : Set} → Empty → A
absurd ()

-- The domain is read in the same scope as the substituted call.
data Demand (Γ : Context) (x : Term) : Result Term → Set where
  skipped : Demand Γ x unavailable
  waiting : Demand Γ x unfinished
  requires : ∀ {A} → Γ ⊢ x ∶ A → Demand Γ x (ready A)

forced : ∀ {Γ f x T} b (g : Valid Γ) → Γ ⊢ App f x ∶ T → Demand Γ x (nextDomain b g f)
forced {Γ} {f} b g typing with Run.functionOf b g (Run.infer b g f)
... | no deny = absurd (deny (_ , _ , Applied.operator (callParts typing)))
... | incomplete _ = waiting
... | yes (A , B , op) with productParts (Formed.formation (validType g op))
...   | both dom _ = requires (argumentBy (Formed.formation dom)
          (λ {C} {D} p → Model.Support.domains byKey {env Γ} {C} {D} {A} {B} (unique g p op)) typing)

-- A successful reading preserves the calls and projections outside
-- of binders. For &{} we also retain which of the two readings it used.
data Shape (τ : Partial) : Expression → Term → Set where
  leaf : ∀ {t v} → instantiate τ t ≡ ready v → Shape τ (atom t) v
  apply : ∀ {e u f a} → Shape τ e f → Shape τ u a → Shape τ (call e u) (App f a)
  project′ : ∀ {k e r} → Shape τ e r → Shape τ (projected k e) (Get on k r)
  empty : ∀ {e f} c → Shape τ e f → Shape τ (emptyCall e) (App f (blank c))
  supply : ∀ {e f a} {lit : Nested} → Shape τ e f → Shape τ (supplied e lit) (App f a)
  scope : ∀ {body t} → Shape τ (scoped body) t

made : ∀ {Γ σ t} b (g : Valid Γ) e → run elaborate b (ready g) σ e ≡ ready t → Shape σ e t
made _ _ (atom _) q = leaf q
made {σ = σ} b g (call l r) q
  with run elaborate b (ready g) σ l in left | run elaborate b (ready g) σ r in right | q
... | ready _ | ready _ | refl = apply (made b g l left) (made b g r right)
... | unfinished | unavailable | ()
... | unfinished | invalid | ()
... | unfinished | unfinished | ()
... | unfinished | ready _ | ()
made {σ = σ} b g (projected k r) q with run elaborate b (ready g) σ r in right | q
... | ready _ | refl = project′ (made b g r right)
made {σ = σ} b g (emptyCall l) q with run elaborate b (ready g) σ l in left | q
... | ready f | p with emptyArgument b g f | p
...   | ready c | refl = empty c (made b g l left)
made {σ = σ} b g (supplied l lit) q with run elaborate b (ready g) σ l in left | q
... | ready f | p with nextDomain b g f | p
...   | ready A | r with lit σ b g (just A) | r
...     | ready _ | refl = supply (made b g l left)
made _ _ (scoped _) _ = scope

data Rebuilt {A : Set} : A → Result A → Set where
  absent : ∀ {x} → Rebuilt x unavailable
  pending : ∀ {x} → Rebuilt x unfinished
  exact : ∀ x → Rebuilt x (ready x)

-- A well-typed reading of &{} determines the outcome of the sort test
-- whenever it finishes. No bound on reduction in the later scope is needed.
choice : ∀ {Γ A} b (g : Valid Γ) c → Γ ⊢ blank c ∶ A →
         Rebuilt c (emptyAt b g A)
choice {A = A} b g c p with Run.formationOf b g (Run.infer b g A)
... | no bad = absurd (bad (validType g p))
... | incomplete _ = pending
... | yes a with Heads.expose b g a sort | c | p
...   | incomplete _ | _ | _ = pending
...   | no _ | asValue | _ = exact asValue
...   | yes _ | asType | _ = exact asType
...   | no deny | asType | t = absurd (deny (Heads.level 0 (unique g t (table′ emptyRow))))
...   | yes (Heads.level i eq) | asValue | t with Heads.forced stop (fixed refl) refl
         (unique g (literal′ emptyRow (table′ emptyRow) (self g (table′ emptyRow)) (λ n → n) complete)
                   (convert t (NestedTyping.universe′ i) eq))
...     | ()

restore-empty : ∀ {Γ T} b (g : Valid Γ) f c → Γ ⊢ App f (blank c) ∶ T →
                Rebuilt (App f (blank c))
                  (emptyArgument b g f >>= λ j → ready (App f (blank j)))
restore-empty b g f c p with nextDomain b g f | forced b g p
... | unavailable | skipped = absent
... | unfinished | waiting = pending
... | ready A | requires x with emptyAt b g A | choice b g c x
...   | unavailable | absent = absent
...   | unfinished | pending = pending
...   | ready _ | exact j = exact (App f (blank j))

-- Compare the candidate with the checked call after substituting local
-- definitions. At a raw leaf, undo cancels the shift past those locals.
module Search {Γ Δ ρ θ σ τ} (b : Nat) (g : Valid Γ)
              (m : Later Γ Δ ρ θ) (ok : RestoresSlots ρ σ τ)
              {v} (aliases : Aliases) (known : Known θ τ aliases v) where
  read = run (prefix aliases) b (ready g) σ

  named : ∀ {e x} → Shape τ e x → namedEmpty (prefix aliases) e ≡ true →
          Meaning v emptyRef (sub θ x)
  named (leaf {var j} eq) q with aliases j | known j eq | q
  ... | emptyRef | p | refl = p
  named (leaf {node _ _} _) ()
  named (apply _ _) ()
  named (project′ _) ()
  named (empty _ _) ()
  named (supply _) ()
  named scope ()

  check-blank : ∀ {x T} f → Meaning v emptyRef x → Γ ⊢ App f x ∶ T →
                Rebuilt (App f x) (Source.applyEmpty b (ready g) (ready f))
  check-blank f (isBlank c) p = restore-empty b g f c p

  restored : ∀ {e t T} → Shape τ e t → Γ ⊢ sub θ t ∶ T → Rebuilt (sub θ t) (read e)
  restored (leaf {t} eq) p with instantiate τ t | instantiate σ t | term ok t | eq
  ... | _ | _ | missing | refl = absent
  ... | _ | _ | kept u | refl rewrite subRen θ ρ var (undo m) u | subId var (λ _ → refl) u = exact u
  restored (apply {e} {u} l r) p
    with namedEmpty (prefix aliases) u in kind | read e | restored l (Applied.operator (callParts p))
  ... | true | _ | absent = absent
  ... | true | _ | pending = pending
  ... | true | _ | exact f = check-blank f (named r kind) p
  ... | false | _ | hit with read u | restored r (Applied.operand′ (callParts p)) | hit
  ...   | _ | _ | absent = absent
  ...   | _ | absent | pending = absent
  ...   | _ | pending | pending = pending
  ...   | _ | exact _ | pending = pending
  ...   | _ | absent | exact _ = absent
  ...   | _ | pending | exact _ = pending
  ...   | _ | exact a | exact h = exact (App h a)
  restored (project′ {k} {e} l) p with RecordRules.receiver p
  ... | _ , rec with read e | restored l rec
  ...   | _ | absent = absent
  ...   | _ | pending = pending
  ...   | _ | exact u = exact (Get on k u)
  restored (empty {e} c l) p with read e | restored l (Applied.operator (callParts p))
  ... | _ | absent = absent
  ... | _ | pending = pending
  ... | _ | exact f with c | p
  ...   | asType | q = restore-empty b g f asType q
  ...   | asValue | q = restore-empty b g f asValue q
  restored (supply _) _ = absent
  restored scope _ = absent

  -- Substituting at a target reference recovers the original initializer.
  module Find where
    Require : Result Term → Set
    Require f = Demand Γ v (f >>= nextDomain b g)

    Parent : Term → Result Term → Set
    Parent t f = t ≡ v → Require f

    none : ∀ {t} → Parent t unavailable
    none _ = skipped

    use : ∀ {f T e} → Shape τ e f → ∀ x → Γ ⊢ App (sub θ f) (sub θ x) ∶ T → Parent (sub θ x) (read e)
    use {e = e} shape x p eq with read e | restored shape (Applied.operator (callParts p))
    ... | _ | absent = skipped
    ... | _ | pending = waiting
    ... | _ | exact h rewrite eq = forced b g p

    found : ∀ {e t f T} → Shape τ e t → Γ ⊢ sub θ t ∶ T → Parent (sub θ t) f →
            Require (search b g σ aliases f e)
    found (leaf {var j} eq) p parent with aliases j | known j eq
    ... | unmarked | _ = skipped
    ... | emptyRef | _ = skipped
    ... | target | same = parent refl
    found (leaf {node _ _} _) _ _ = skipped
    found (apply {e} {a = x} l r) p _
      with search b g σ aliases unavailable e | found {f = unavailable} l (Applied.operator (callParts p)) none
    ... | unavailable | _ = found {f = read e} r (Applied.operand′ (callParts p)) (use l x p)
    ... | unfinished | waiting = waiting
    ... | ready _ | demand = demand
    found (project′ rec) p _ with RecordRules.receiver p
    ... | _ , t = found {f = unavailable} rec t none
    found (empty _ l) p _ = found {f = unavailable} l (Applied.operator (callParts p)) none
    found (supply l) p _ = found {f = unavailable} l (Applied.operator (callParts p)) none
    found scope _ _ = skipped

one-entry : ∀ {Γ Δ σ τ aliases v t T} b (g : Valid Γ) c (d : Valid Δ) →
            Site Γ Δ σ τ aliases v → ∀ e exp →
            entry τ c d e exp ≡ ready t → Δ ⊢ t ∶ T →
            Demand Γ v (caller b g σ aliases e >>= nextDomain b g)
one-entry {aliases = aliases} b g c d (site m ok known) (build e) exp eq x =
  F.found {f = unavailable} (made c d e eq) (collapse m d x) F.none
  where module F = Search.Find b g m ok aliases known
one-entry b g c d at (inline _) exp eq x = skipped
one-entry b g c d at emptyField exp eq x = skipped

-- Follow the actual successful initializer checks, even if they used
-- a different reduction budget from the search.
scan : ∀ {Γ Δ σ τ aliases v result} b (g : Valid Γ) c (d : Valid Δ) →
       Site Γ Δ σ τ aliases v → ∀ row prev ks (vs : Entries ks) →
       initializers τ c d row prev ks vs ≡ ready result →
       Demand Γ v (laterDomain b g σ aliases vs)
scan b g c d at row prev [] Source.end _ = skipped
scan {σ = σ} {τ} {aliases = aliases} b g c d at row prev (k ∷ ks) (consEntry e vs) done
  with entry τ c d e (expectedField τ c d row prev k vs) in eq | done
... | ready v | rest with Run.infer c d v | rest
...   | yes (A , x) | ok
        with caller b g σ aliases e
           | one-entry b g c d at e (expectedField τ c d row prev k vs) eq x
...     | ready _ | hit = hit
...     | unfinished | waiting = waiting
...     | unavailable | skipped
          with initializers (lift inner τ) c (local✓ d (Formed.formation (validType d x)) x)
                 row (k ∷ prev) ks vs in tail | ok
...       | ready _ | _ =
            scan b g c innerD (next d at e (expectedField τ c d row prev k vs) eq)
              row (k ∷ prev) ks vs tail
  where innerD = local✓ d (Formed.formation (validType d x)) x

-- This is the fallback in expectedField. If the later initializers
-- check, any domain it selects also types the value we bound first.
field-demand : ∀ {Γ ρ σ τ v A result} b (g : Valid Γ) c (x : Γ ⊢ v ∶ A) →
               RestoresSlots ρ σ τ → ∀ row prev ks (vs : Entries ks) →
               initializers (lift inner σ) c (local✓ g (Formed.formation (validType g x)) x)
                 row prev ks vs ≡ ready result →
               Demand Γ v (laterDomain b g (push unavailable σ) current vs)
field-demand b g c x ok row prev ks vs done =
  scan b g c (local✓ g (Formed.formation (validType g x)) x)
    (first ok) row prev ks vs done

-- Exposing the two readings of &{} to the search must leave the
-- ordinary application exactly as the general literal builder made it.
same-argument : ∀ {Γ} b (g : Valid Γ) σ f →
                run elaborate b (ready g) σ (emptyCall f) ≡
                run elaborate b (ready g) σ (supplied f (Source.makeLiteral [] Source.end))
same-argument b g σ f with run elaborate b (ready g) σ f
... | unavailable = refl
... | invalid = refl
... | unfinished = refl
... | ready op with nextDomain b g op
...   | unavailable = refl
...   | invalid = refl
...   | unfinished = refl
...   | ready A with emptyAt b g A
...     | unavailable = refl
...     | invalid = refl
...     | unfinished = refl
...     | ready _ = refl

-- An empty field keeps its ordinary reading, including when there is
-- no expected type. Only the search distinguishes this entry.
same-field : ∀ {Γ} b (g : Valid Γ) σ exp →
             entry σ b g emptyField exp ≡ entry σ b g (inline (Source.makeLiteral [] Source.end)) exp
same-field b g σ (ready nothing) = refl
same-field b g σ (ready (just A)) = refl
same-field b g σ unavailable = refl
same-field b g σ unfinished = refl
same-field b g σ invalid = refl

-- In the shadowing test the lambda's parameter stays at index zero.
-- Skipping i and f moves kind from index three to index one.
module Shadow where
  open import NestedTyping using (param✓; nil✓; product; universe′)
  open Source using (U; bind; result; finish; abstraction)

  g = param✓ nil✓ (product (universe′ 0) (universe′ 1))
  σ = push unavailable (push unavailable here)
  h = bind (U 0) (result (U 1))
  body = App (var 3) (var 0)

  same-lambda : run elaborate 8 (ready g) σ (finish (abstraction h body)) ≡
                run elaborate 8 (ready g) σ (Source.under h (finish body))
  same-lambda = refl

  shadow : run (prefix current) 8 (ready g) σ (finish (abstraction h body)) ≡
           ready (abstraction h (App (var 1) (var 0)))
  shadow = refl
