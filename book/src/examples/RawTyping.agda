{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

open import Agda.Builtin.Bool using (Bool)
module RawTyping (records : Bool) where

open import RawTerms records
open import LevelModel public using () renaming (max to maxN)
open import RawConversion records using (U; Both; both; equal; Empty; Absent; miss; Select; pick; pickWalk)
open import RawDefinitions records
open import RawExchange records using (levels)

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

-- A unique selection for every declared key rules out duplicates and omissions.
-- In the other direction, a key absent from the row must be absent from the literal.
Covers : List Nat → List Nat → Set
Covers ks js = ∀ {k} → Absent k ks → Absent k js

data Field (e : Enabled records) (r : Term) (k : Nat) : Term → Term → Set where
  head : ∀ {A B} → Field e r k (RCons e k A B) A
  next : ∀ {j A B C} → Field e r k (B [ Get e j r ]) C → Field e r k (RCons e j A B) C

renameField : ∀ {e r k R A} ρ → Field e r k R A → Field e (ren ρ r) k (ren ρ R) (ren ρ A)
renameField ρ head = head
renameField {e} {r} ρ (next {j} {B = B} p) with renameField ρ p
... | q rewrite renSingle ρ B (Get e j r) = next q

subField : ∀ {e r k R A} σ → Field e r k R A → Field e (sub σ r) k (sub σ R) (sub σ A)
subField σ head = head
subField {e} {r} σ (next {j} {B = B} p) with subField σ p
... | q rewrite subSingle σ B (Get e j r) = next q

-- Named rigid declarations can be bound at the outside of a judgment.
-- Both comparisons use the same formation, introduction and elimination rules.
module Judgments (Conversion : Env → Term → Term → Set) where
  infix 3 _⊢_∶_
  mutual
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
      convert : ∀ {t A B j} → Γ ⊢ t ∶ A → Γ ⊢ B ∶ U j → Conversion (env Γ) A B → Γ ⊢ t ∶ B
      table′ : ∀ {e ks R i} → Row e Γ ks R i → Γ ⊢ R ∶ U i
      literal′ : ∀ {e ks R T i js xs} → Row e Γ ks R i → Γ ⊢ T ∶ U i → Conversion (env Γ) T R →
                 Covers ks js → Entries e Γ js xs R → Γ ⊢ Rec e js T xs ∶ T
      get′ : ∀ {e ks R i r k A} → Row e Γ ks R i → Γ ⊢ r ∶ R → Field e r k R A →
             Γ ⊢ Get e k r ∶ A

    data Row (e : Enabled records) (Γ : Context) : List Nat → Term → Nat → Set where
      emptyRow : Row e Γ [] (RNil e) 0
      column : ∀ {k ks A B i j} → Absent k ks → Γ ⊢ A ∶ U i → Row e (param Γ A) ks B j →
               Row e Γ (k ∷ ks) (RCons e k A B) (maxN i j)

    data Entries (e : Enabled records) (Γ : Context) (js : List Nat) (xs : Fields (slots js)) : Term → Set where
      complete : Entries e Γ js xs (RNil e)
      value : ∀ {k A B} (p : Select k js) → Γ ⊢ pick p xs ∶ A →
              Entries e Γ js xs (B [ pick p xs ]) → Entries e Γ js xs (RCons e k A B)

  -- Well-formed starting contexts supply a type for every assumption and definition.
  data Valid : Context → Set where
    nil✓ : Valid nil
    param✓ : ∀ {Γ A i} → Valid Γ → Γ ⊢ A ∶ U i → Valid (param Γ A)
    local✓ : ∀ {Γ A v i} → Valid Γ → Γ ⊢ A ∶ U i → Γ ⊢ v ∶ A → Valid (local Γ A v)

  record Formed (Γ : Context) (A : Term) : Set where
    pattern
    constructor atLevel
    field
      level : Nat
      formation : Γ ⊢ A ∶ U level
  productParts : ∀ {Γ A B T} → Γ ⊢ Pi A B ∶ T → Both (Formed Γ A) (Formed (param Γ A) B)
  productParts (product a b) = both (atLevel _ a) (atLevel _ b)
  productParts (convert p _ _) = productParts p

module Renaming (C : Env → Term → Term → Set) (Moves : Context → Context → Ren → Set)
  (pos : ∀ {Γ Δ ρ} → Moves Γ Δ ρ → ∀ {i A} → Lookup Γ i A → Lookup Δ (ρ i) (ren ρ A))
  (underParam : ∀ {Γ Δ ρ} A → Moves Γ Δ ρ → Moves (param Γ A) (param Δ (ren ρ A)) (liftR inner ρ))
  (underLocal : ∀ {Γ Δ ρ} A v → Moves Γ Δ ρ →
                Moves (local Γ A v) (local Δ (ren ρ A) (ren ρ v)) (liftR inner ρ))
  (preserve : ∀ {Γ Δ ρ t u} → Moves Γ Δ ρ → C (env Γ) t u → C (env Δ) (ren ρ t) (ren ρ u)) where
  open Judgments C

  mutual
    renameTyped : ∀ {Γ Δ ρ t T} → Moves Γ Δ ρ → Γ ⊢ t ∶ T → Δ ⊢ ren ρ t ∶ ren ρ T
    renameTyped m (variable′ p) = variable′ (pos m p)
    renameTyped m (universe′ i) = universe′ i
    renameTyped m (product a b) = product (renameTyped m a) (renameTyped (underParam _ m) b)
    renameTyped m (lambda a b t) = lambda (renameTyped m a) (renameTyped (underParam _ m) b)
                                          (renameTyped (underParam _ m) t)
    renameTyped {ρ = ρ} m (apply′ {B = B} {a = a} f x) rewrite renSingle ρ B a =
      apply′ (renameTyped m f) (renameTyped m x)
    renameTyped {ρ = ρ} m (let′ {v = v} {B = B} a x t) rewrite renSingle ρ B v =
      let′ (renameTyped m a) (renameTyped m x) (renameTyped (underLocal _ _ m) t)
    renameTyped {ρ = ρ} m (convert t b p) =
      convert (renameTyped m t) (renameTyped m b) (preserve m p)
    renameTyped m (table′ h) = table′ (renameRow m h)
    renameTyped {ρ = ρ} m (literal′ h t eq c xs) =
      literal′ (renameRow m h) (renameTyped m t) (preserve m eq)
               c (renameEntries m xs)
    renameTyped m (get′ h r p) = get′ (renameRow m h) (renameTyped m r) (renameField _ p)

    renameRow : ∀ {e Γ Δ ρ ks R i} → Moves Γ Δ ρ → Row e Γ ks R i → Row e Δ ks (ren ρ R) i
    renameRow m emptyRow = emptyRow
    renameRow m (column f a b) = column f (renameTyped m a) (renameRow (underParam _ m) b)

    renameEntries : ∀ {e Γ Δ ρ js xs R} → Moves Γ Δ ρ → Entries e Γ js xs R →
                    Entries e Δ js (renFields ρ xs) (ren ρ R)
    renameEntries m complete = complete
    renameEntries {ρ = ρ} {xs = xs} m (value {B = B} p x rest)
      with renameTyped m x | renameEntries m rest
    ... | y | ys rewrite renSingle ρ B (pick p xs) | pickWalk names ρ p xs refl = value p y ys

module Substitution (C : Env → Term → Term → Set) (Gives : Context → Context → Sub → Set)
  (termAt : ∀ {Γ Δ σ} → Gives Γ Δ σ → ∀ {i A} → Lookup Γ i A →
            Judgments._⊢_∶_ C Δ (σ i) (sub σ A))
  (underParam : ∀ {Γ Δ σ A i} → Gives Γ Δ σ → Judgments._⊢_∶_ C Γ A (U i) →
                Gives (param Γ A) (param Δ (sub σ A)) (liftS inner σ))
  (underLocal : ∀ {Γ Δ σ A v i} → Gives Γ Δ σ →
                Judgments._⊢_∶_ C Γ A (U i) → Judgments._⊢_∶_ C Γ v A →
                Gives (local Γ A v) (local Δ (sub σ A) (sub σ v)) (liftS inner σ))
  (preserve : ∀ {Γ Δ σ t u x i} → Gives Γ Δ σ →
              Judgments._⊢_∶_ C Γ x t → Judgments._⊢_∶_ C Γ u (U i) →
              C (env Γ) t u → C (env Δ) (sub σ t) (sub σ u)) where
  open Judgments C

  mutual
    substitute : ∀ {Γ Δ σ t T} → Gives Γ Δ σ → Γ ⊢ t ∶ T → Δ ⊢ sub σ t ∶ sub σ T
    substitute m (variable′ p) = termAt m p
    substitute m (universe′ i) = universe′ i
    substitute m (product a b) = product (substitute m a) (substitute (underParam m a) b)
    substitute m (lambda a b t) = lambda (substitute m a) (substitute (underParam m a) b)
                                         (substitute (underParam m a) t)
    substitute {σ = σ} m (apply′ {B = B} {a = a} f x) rewrite subSingle σ B a =
      apply′ (substitute m f) (substitute m x)
    substitute {σ = σ} m (let′ {v = v} {B = B} a x t) rewrite subSingle σ B v =
      let′ (substitute m a) (substitute m x) (substitute (underLocal m a x) t)
    substitute {σ = σ} m (convert t b p) =
      convert (substitute m t) (substitute m b) (preserve m t b p)
    substitute m (table′ h) = table′ (subRow m h)
    substitute {σ = σ} m lit@(literal′ h t eq c xs) =
      literal′ (subRow m h) (substitute m t) (preserve m lit (table′ h) eq) c (subEntries m xs)
    substitute m (get′ h r p) = get′ (subRow m h) (substitute m r) (subField _ p)

    subRow : ∀ {e Γ Δ σ ks R i} → Gives Γ Δ σ → Row e Γ ks R i → Row e Δ ks (sub σ R) i
    subRow m emptyRow = emptyRow
    subRow m (column f a b) = column f (substitute m a) (subRow (underParam m a) b)

    subEntries : ∀ {e Γ Δ σ js xs R} → Gives Γ Δ σ → Entries e Γ js xs R →
                 Entries e Δ js (subFields σ xs) (sub σ R)
    subEntries m complete = complete
    subEntries {σ = σ} {xs = xs} m (value {B = B} p x rest)
      with substitute m x | subEntries m rest
    ... | y | ys rewrite subSingle σ B (pick p xs) | pickWalk terms σ p xs refl = value p y ys

open Judgments In public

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

open Renaming In Renames position liftP liftD
  (λ m → renameIn _ (λ q → unfold (body m q))) public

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

open Substitution In Assigns typed (λ m _ → underP _ m) (λ m _ _ → underD _ _ m)
  (λ m _ _ → substIn _ (equations m)) public

argument : ∀ {Γ A a} → Γ ⊢ a ∶ A → Assigns (param Γ A) Γ (single a)
typed (argument {A = A} {a} x) hereP rewrite dropRaised a A = x
typed (argument {a = a} x) (skipP {B = B} p) rewrite dropRaised a B = variable′ p
equations (argument {a = a} x) = supply a

initializer : ∀ {Γ A v} → Γ ⊢ v ∶ A → Assigns (local Γ A v) Γ (single v)
typed (initializer {A = A} {v} x) hereD rewrite dropRaised v A = x
typed (initializer {v = v} x) (skipD {B = B} p) rewrite dropRaised v B = variable′ p
equations (initializer {v = v} x) = discharge v

open Formed

lookupFormed : ∀ {Γ i A} → Valid Γ → Lookup Γ i A → Formed Γ A
lookupFormed (param✓ g a) hereP = atLevel _ (renameTyped weakenP a)
lookupFormed (local✓ g a x) hereD = atLevel _ (renameTyped weakenD a)
lookupFormed (param✓ g a) (skipP p) with lookupFormed g p
... | atLevel _ b = atLevel _ (renameTyped weakenP b)
lookupFormed (local✓ g a x) (skipD p) with lookupFormed g p
... | atLevel _ b = atLevel _ (renameTyped weakenD b)

fieldFormed : ∀ {e h Γ ks R i r k A} → Row h Γ ks R i →
              (∀ {j B} → Field e r j R B → Γ ⊢ Get e j r ∶ B) → Field e r k R A → Formed Γ A
fieldFormed (column _ a _) projectAt head = atLevel _ a
fieldFormed (column _ a b) projectAt (next p) =
  fieldFormed (subRow (argument (projectAt head)) b) (λ q → projectAt (next q)) p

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
typeFormed g (table′ {i = i} _) = atLevel _ (universe′ i)
typeFormed g (literal′ _ t _ _ _) = atLevel _ t
typeFormed g (get′ h r p) = fieldFormed h (get′ h r) p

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

-- A row with distinct keys cannot select the same key again in its tail.
absentField : ∀ {e h Γ r k ks R i A} → Row h Γ ks R i →
              (∀ {j B} → Field e r j R B → Γ ⊢ Get e j r ∶ B) →
              Field e r k R A → Absent k ks → Empty
absentField (column _ _ _) typed head (miss n _) = n refl
absentField (column _ _ b) typed (next p) (miss _ a) =
  absentField (subRow (argument (typed head)) b) (λ q → typed (next q)) p a

uniqueField : ∀ {e h h′ Γ r k ks js R S i j A B} →
              Row h Γ ks R i → (∀ {l C} → Field e r l R C → Γ ⊢ Get e l r ∶ C) → Field e r k R A →
              Row h′ Γ js S j → (∀ {l C} → Field e r l S C → Γ ⊢ Get e l r ∶ C) → Field e r k S B →
              In (env Γ) R S → In (env Γ) A B
uniqueField _ _ head _ _ head eq with splitRow eq
... | both _ (both types _) = types
uniqueField _ _ head (column n _ b) t (next q) eq with splitRow eq
... | both refl _ with absentField (subRow (argument (t head)) b) (λ p → t (next p)) q n
...   | ()
uniqueField (column n _ b) t (next p) _ _ head eq with splitRow eq
... | both refl _ with absentField (subRow (argument (t head)) b) (λ q → t (next q)) p n
...   | ()
uniqueField (column _ _ b) t (next p) (column _ _ d) u (next q) eq with splitRow eq
... | both refl (both _ tails) =
  uniqueField (subRow (argument (t head)) b) (λ v → t (next v)) p
              (subRow (argument (u head)) d) (λ v → u (next v)) q
              (substIn (single _) (supply _) tails)

-- For this annotated grammar every term has at most one type up to conversion.
lookupUnique : ∀ {Γ i A B} → Lookup Γ i A → Lookup Γ i B → A ≡ B
lookupUnique hereP hereP = refl
lookupUnique hereD hereD = refl
lookupUnique (skipP p) (skipP q) = cong (ren suc) (lookupUnique p q)
lookupUnique (skipD p) (skipD q) = cong (ren suc) (lookupUnique p q)

mutual
  unique : ∀ {Γ t A B} → Γ ⊢ t ∶ A → Γ ⊢ t ∶ B → In (env Γ) A B
  unique (convert p _ eq) q = trans (reverse eq) (unique p q)
  unique p (convert q _ eq) = trans (unique p q) eq
  unique (variable′ p) (variable′ q) = raw (equality (lookupUnique p q))
  unique (universe′ _) (universe′ _) = raw equal
  unique (product a b) (product c d)
    with levels (fullExpansion (unique a c)) | levels (fullExpansion (unique b d))
  ... | refl | refl = raw equal
  unique (lambda _ _ _) (lambda _ _ _) = raw equal
  unique (apply′ {a = a} f _) (apply′ g _) with localPiInjective (unique f g)
  ... | both _ results = substIn (single a) (supply a) results
  unique (let′ {v = v} _ _ t) (let′ _ _ u) = substIn (single v) (discharge v) (unique t u)
  unique (literal′ _ _ _ _ _) (literal′ _ _ _ _ _) = raw equal
  unique (get′ h r p) (get′ g s q) = uniqueField h (get′ h r) p g (get′ g s) q (unique r s)
  unique (table′ h) (table′ g) with uniqueLevel h g
  ... | refl = raw equal

  uniqueLevel : ∀ {e h Γ ks js R i j} → Row e Γ ks R i → Row h Γ js R j → i ≡ j
  uniqueLevel emptyRow emptyRow = refl
  uniqueLevel (column _ a b) (column _ c d) =
    cong₂ maxN (levels (fullExpansion (unique a c))) (uniqueLevel b d)
