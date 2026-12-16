{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module InitializerScope where

open import FamilyConstructors using (Result; ready; unavailable; invalid; _>>=_)
open import Agda.Builtin.Bool using (true; false)
open import RawTerms true
open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawEquality true using (yes; no; incomplete)
open import RawConversion true using (Both; both; Empty)
open import RecordSource using (Partial; here; push; lift; instantiate; arguments; nextDomain;
  Aliases; extend; current; entry; caller; build; inline; search; Expression; atom; call; projected; supplied; scoped; Nested;
  run; prefix; make; argumentAt)
open import NestedChecking using (module Run; argumentBy; byKey; callParts;
  module Applied; module RecordRules; Typed)
open import NestedTransport using (weakerD; moveEq; renameTyped; substitute; initializer)
open import NestedTyping using (Valid; local✓; variable′; convert; _⊢_∶_; unique; productParts; Formed)
open import NestedReduction using (validType)
open import RawChecking true using (module Model)
open import RawTyping true using (env; Context; local; hereD)
open import RawDefinitions true using (asRenaming; dropRaised)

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

-- The skipped slots are transparent local definitions, including the
-- initializer whose domain we are looking for. We never skip a parameter.
data Later (Γ : Context) : Context → Ren → Set where
  initial : Later Γ Γ (λ i → i)
  more : ∀ {Δ ρ A v} → Later Γ Δ ρ → Later Γ (local Δ A v) (λ i → suc (ρ i))

-- Start a new search even when this reading already skipped outer
-- fields. The available slots agree with themselves.
restart : ∀ {ρ σ τ} → RestoresSlots ρ σ τ → RestoresSlots (λ i → i) σ σ
restart {σ = σ} {τ} ok i with σ i | τ i | ok i
... | unavailable | _ | missing = missing
... | ready _ | _ | kept u = identical u (unchanged u)
  where
    identical : ∀ t {u} → ren (λ j → j) t ≡ u → Restores (ren (λ j → j)) (ready u) (ready t)
    identical t refl = kept t

-- At the later initializer every marked name has one common type.
-- A lookup uses this fact only for checking, never for replacing a value.
Known : Context → Partial → Aliases → Term → Set
Known Δ τ aliases W = ∀ j {x} → aliases j ≡ true → τ j ≡ ready x → Δ ⊢ x ∶ W

record Site (Γ Δ : Context) (ρ : Ren) (σ τ : Partial) (i : Nat) (aliases : Aliases) : Set where
  pattern
  constructor site
  field
    steps : Later Γ Δ ρ
    slotsOK : RestoresSlots ρ σ τ
    W : Term
    originalAt : Δ ⊢ var i ∶ W
    known : Known Δ τ aliases W

first : ∀ {Γ ρ σ τ A v} → RestoresSlots ρ σ τ →
        Site Γ (local Γ A v) suc (push unavailable σ) (lift inner σ) 0 current
first ok = site (more initial) (skip (restart ok)) _ (variable′ hereD)
  λ { zero _ refl → variable′ hereD ; (suc _) () }

-- A new mark requires a bare reference whose reading has the common type.
reference : ∀ {Δ τ aliases W b v} {d : Valid Δ} → Known Δ τ aliases W →
            ∀ e exp → extend aliases e 0 ≡ true → entry τ b d e exp ≡ ready v → Δ ⊢ v ∶ W
reference k (build (atom (var j))) _ = k j
reference k (build (atom (node _ _))) _ ()
reference k (build (call _ _)) _ ()
reference k (build (projected _ _)) _ ()
reference k (build (supplied _ _)) _ ()
reference k (build (scoped _)) _ ()
reference k (inline _) _ ()

next : ∀ {Γ Δ ρ σ τ i aliases A v b} (d : Valid Δ) → Δ ⊢ v ∶ A →
       Site Γ Δ ρ σ τ i aliases → ∀ e exp → entry τ b d e exp ≡ ready v →
       Site Γ (local Δ A v) (λ j → suc (ρ j)) (push unavailable σ) (lift inner τ)
            (suc i) (extend aliases e)
next {Δ = Δ} {τ = τ} {aliases = aliases} {A} {v} {b} d x (site m ok W src k) e exp eq =
  site (more m) (skip ok) (ren suc W) (renameTyped weakerD src) after
  where
    after : Known (local Δ A v) (lift inner τ) (extend aliases e) (ren suc W)
    after zero mark refl =
      convert (variable′ hereD) (renameTyped weakerD (Formed.formation (validType d same)))
        (moveEq {Δ} {local Δ A v} {suc} {A} {W} weakerD (unique d x same))
      where same = reference {b = b} {d = d} k e exp mark eq
    after (suc j) mark q with τ j in lookup | q
    ... | ready _ | refl = renameTyped weakerD (k j mark lookup)

raise : ∀ {Γ Δ ρ t T} → Later Γ Δ ρ → Γ ⊢ t ∶ T → Δ ⊢ ren ρ t ∶ ren ρ T
raise {t = t} {T} initial p rewrite unchanged t | unchanged T = p
raise {t = t} {T} (more {ρ = ρ} steps) p
  rewrite sym (renRen suc ρ _ (λ i → refl) t) | sym (renRen suc ρ _ (λ i → refl) T) =
  renameTyped weakerD (raise steps p)

-- If a call checks after the skipped definitions, substitute
-- their values back. The function itself had no use for those slots.
lower : ∀ {Γ Δ ρ f A B} → Later Γ Δ ρ → Valid Δ → Δ ⊢ ren ρ f ∶ Pi A B →
        Σ Term (λ C → Σ Term (λ D → Γ ⊢ f ∶ Pi C D))
lower {f = f} initial _ p rewrite unchanged f = _ , _ , p
lower {f = f} (more {ρ = ρ} {v = v} steps) (local✓ d _ x) p
  rewrite sym (renRen suc ρ _ (λ i → refl) f) with substitute (initializer d x) p
... | op rewrite dropRaised v (ren ρ f) = lower {f = f} steps d op

-- The argument type follows from the ordinary application rule and uniqueness.
forced : ∀ {Γ Δ ρ b f x A T} (g : Valid Γ) → Valid Δ → Later Γ Δ ρ →
         nextDomain b g f ≡ ready A →
         Δ ⊢ App (ren ρ f) x ∶ T → Δ ⊢ x ∶ ren ρ A
forced {Δ = Δ} {ρ} {b} {f} g d m q typing with Run.functionOf b g (Run.infer b g f) | q
... | no _ | ()
... | incomplete _ | ()
... | yes (A , B , op) | refl with productParts (Formed.formation (validType d (raise m op)))
...     | both dom _ = argumentBy (Formed.formation dom)
           (λ {C} {D} p → Model.Support.domains byKey {env Δ} {C} {D}
                {ren ρ A} {ren (liftR inner ρ) B} (unique d p (raise m op))) typing

-- A successful reading preserves the calls and projections outside
-- of binders. The proof does not need the result of a literal or lambda.
data Shape (τ : Partial) : Expression → Term → Set where
  leaf : ∀ {t v} → instantiate τ t ≡ ready v → Shape τ (atom t) v
  apply : ∀ {e u f a} → Shape τ e f → Shape τ u a → Shape τ (call e u) (App f a)
  project′ : ∀ {k e r} → Shape τ e r → Shape τ (projected k e) (Get on k r)
  supply : ∀ {e f a} {lit : Nested} → Shape τ e f → Shape τ (supplied e lit) (App f a)
  scope : ∀ {body t} → Shape τ (scoped body) t

made : ∀ {σ b Γ t} e → make e σ b Γ ≡ ready t → Shape σ e t
made (atom _) q = leaf q
made {σ} {b} {Γ} (call l r) q
  with make l σ b Γ in left | make r σ b Γ in right | q
... | ready _ | ready _ | refl = apply (made l left) (made r right)
made {σ} {b} {Γ} (projected k r) q with make r σ b Γ in right | q
... | ready _ | refl = project′ (made r right)
made {σ} {b} {Γ} (supplied l lit) q with make l σ b Γ in left | q
... | ready f | p with argumentAt σ b Γ f lit | p
...   | ready _ | refl = supply (made l left)
made (scoped _) _ = scope

-- A candidate prefix must be available before checking the current
-- initializer. Restoring the skipped slots recovers its exact function.
restored : ∀ {ρ σ τ e t} → RestoresSlots ρ σ τ → Shape τ e t →
           Restores (ren ρ) (ready t) (run prefix σ e)
restored {σ = σ} {τ} ok (leaf {t} eq) with instantiate τ t | term ok t | eq
... | _ | p | refl = p
restored {σ = σ} ok (apply {e} {u} p q)
  with run prefix σ e | restored ok p | run prefix σ u | restored ok q
... | unavailable | missing | _ | _ = missing
... | ready _ | kept _ | unavailable | missing = missing
... | ready _ | kept h | ready _ | kept a = kept (App h a)
restored {σ = σ} ok (project′ {k} {e} p) with run prefix σ e | restored ok p
... | unavailable | missing = missing
... | ready _ | kept u = kept (Get on k u)
restored ok (supply _) = missing
restored ok scope = missing

-- Every hit in a well-typed reading identifies an actual application.
module Search {Δ ρ σ τ W} (aliases : Aliases) (h : Term)
              (ok : RestoresSlots ρ σ τ) (known : Known Δ τ aliases W) where
  Hit = Σ Term (λ x → Both (Δ ⊢ x ∶ W) (Typed Δ (App (ren ρ h) x)))

  -- Only an immediate argument can use the enclosing function.
  Parent : Term → Result Term → Set
  Parent t f = Δ ⊢ t ∶ W → f ≡ ready h → Hit

  none : ∀ {t} → Parent t unavailable
  none _ ()

  use : ∀ {f x T e} → Shape τ e f → Δ ⊢ App f x ∶ T → Parent x (run prefix σ e)
  use {e = e} shape p atW eq with run prefix σ e | restored ok shape | eq
  ... | _ | missing | ()
  ... | _ | kept _ | refl = _ , both atW (_ , p)

  found : ∀ {e t f T} → Shape τ e t → Δ ⊢ t ∶ T → Parent t f →
          search σ aliases f e ≡ ready h → Hit
  found (leaf {var j} eq) p parent hit with aliases j in mark | hit
  ... | false | ()
  ... | true | e = parent (known j mark eq) e
  found (leaf {node _ _} _) _ _ ()
  found (apply {e} l r) p _ hit with search σ aliases unavailable e in left | hit
  ... | unavailable | other = found r (Applied.operand′ (callParts p)) (use l p) other
  ... | ready _ | refl = found l (Applied.operator (callParts p)) none left
  found (project′ rec) p _ hit with RecordRules.receiver p
  ... | _ , t = found rec t none hit
  found (supply l) p _ hit = found l (Applied.operator (callParts p)) none hit
  found scope _ _ ()

-- These two results cover the two conclusive answers from nextDomain.
caller-domain : ∀ {Γ Δ ρ σ τ b i aliases e t h A T} (g : Valid Γ) → Valid Δ →
                Site Γ Δ ρ σ τ i aliases → Shape τ e t →
                caller σ aliases (build e) ≡ ready h → nextDomain b g h ≡ ready A →
                Δ ⊢ t ∶ T → Δ ⊢ var i ∶ ren ρ A
caller-domain {Δ = Δ} {b = b} {aliases = aliases} {h = h} g d (site m ok W src known) shape hit q typing
  with Search.found {Δ} aliases h ok known shape typing (Search.none {Δ} aliases h ok known) hit
... | x , both atW (_ , p) =
  convert src (Formed.formation (validType d arg)) (unique d atW arg)
  where arg = forced {b = b} {f = h} g d m q p

caller-invalid : ∀ {Γ Δ ρ σ τ b i aliases e t h T} (g : Valid Γ) → Valid Δ →
                 Site Γ Δ ρ σ τ i aliases → Shape τ e t →
                 caller σ aliases (build e) ≡ ready h → nextDomain b g h ≡ invalid →
                 Δ ⊢ t ∶ T → Empty
caller-invalid {Δ = Δ} {b = b} {aliases = aliases} {h = h} g d (site m ok W src known) shape hit q typing
  with Run.functionOf b g (Run.infer b g h) | q
     | Search.found {Δ} aliases h ok known shape typing (Search.none {Δ} aliases h ok known) hit
... | no refute | refl | _ , both _ (_ , p) =
  refute (lower {f = h} m d (Applied.operator (callParts p)))
