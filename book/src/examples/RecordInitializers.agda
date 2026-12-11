{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordInitializers where

open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import FunctionTerms hiding (scopes)
open import FunctionConversion using (U; _≈_; equal; chain; step; zeta; stay; Both; both)
open import LocalDefinitions using (subConv; In; localPiInjective; dropRaised)
open import FunctionTyping using (Context; local; env; Valid; local✓; _⊢_∶_; let′; Formed;
                                  atLevel; poly; param; param✓; universe′; hereP; skipP; typeFormed; productParts;
                                  apply′; convert; unique)
open import FunctionChecking using (module Rules; Applied; callParts)
open import FunctionNormalization using (module WithBudget; module WithNormalForms; complete; exhausted;
                                         next; advance; halt)
open import RecordFieldComparison using (Field; labelled; Attempt; andThen; done; invalid; stopped;
                                         pending; module Using)
open import RecordLiteralChecking using (Projection; projectIn)
import LexicalDefaults as Defaults
import HandleTransfer as H

-- Name resolution and constraint solving supply a key, type and initializer.
-- Both terms are in scope immediately before that field's local definition.
data Written : Set where
  start : Written
  add : Written → Nat → Term → Term → Written

scope : Context → Written → Context
scope Γ start = Γ
scope Γ (add earlier _ A v) = local (scope Γ earlier) A v

fromOuter : Written → Ren
fromOuter start i = i
fromOuter (add earlier _ _ _) i = suc (fromOuter earlier i)

-- The expected declaration keeps its own field binders when moved under the lets.
moveType : Ren → List Field → List Field
moveType ρ [] = []
moveType ρ (labelled k A ∷ rest) = labelled k (ren ρ A) ∷ moveType (liftR inner ρ) rest

entries : Nat → Written → List Field
entries offset start = []
entries offset (add earlier k _ _) = labelled k (var offset) ∷ entries (suc offset) earlier

wrap : Written → Term → Term
wrap start t = t
wrap (add earlier _ A v) t = wrap earlier (Let A v t)

close : Written → Term → Term
close start t = t
close (add earlier _ _ v) t = close earlier (t [ v ])

wrap-typed : ∀ {Γ t T} (fields : Written) → Valid (scope Γ fields) →
             scope Γ fields ⊢ t ∶ T → Γ ⊢ wrap fields t ∶ close fields T
wrap-typed start g p = p
wrap-typed (add earlier _ A v) (local✓ g a x) p = wrap-typed earlier g (let′ a x p)

close-converts : ∀ fields {t u} → t ≈ u → close fields t ≈ close fields u
close-converts start eq = eq
close-converts (add earlier _ _ v) eq = close-converts earlier (subConv (single v) eq)

wrap-computes : ∀ fields t → wrap fields t ≈ close fields t
wrap-computes start t = equal
wrap-computes (add earlier _ A v) t = chain (wrap-computes earlier (Let A v t))
  (close-converts earlier (step (zeta (stay v) (stay t))))

-- The returned code has a let for each field, even when several refer to the same value.
record Result (Γ : Context) : Set where
  constructor result
  field
    code type value : Term
    typed : Γ ⊢ code ∶ type
    computes : code ≈ value

projectWritten : ∀ budget Γ → List Field → Written → Nat → Attempt (Result Γ)
projectWritten budget Γ declaration fields k =
  andThen (Using.inspect (WithBudget.service budget) (Rules.validateContext (scope Γ fields))) λ g →
  andThen (projectIn budget g (moveType (fromOuter fields) declaration) (entries 0 fields) k) λ p →
  let t = Projection.value p
      T = Projection.type p
  in done (result (wrap fields t) (close fields T) (close fields t)
                  (wrap-typed fields g (Projection.typing p)) (wrap-computes fields t))

ScopeChain : Context → Set
ScopeChain Γ = List (List (Defaults.Entry Γ))

-- All holes here share a single unknown value and have the same known target.
-- Each hole carries the default scopes visible at its own source position.
firstRegistered : ∀ {Γ T} → Nat → (g : Valid Γ) → (target : Formed Γ T) →
                  List (ScopeChain Γ) → Attempt (Maybe (Σ Term (λ t → Γ ⊢ t ∶ T)))
firstRegistered budget g target [] = done nothing
firstRegistered budget g target (scopes ∷ later) with Defaults.Search.Using.lookup g target
  (WithNormalForms.conversion (WithBudget.service budget)) scopes
... | complete ([] , _) = firstRegistered budget g target later
... | complete (i ∷ [] , proof) = done (just (var i , Defaults.Search.selected g target proof))
... | complete (_ ∷ _ ∷ _ , _) = invalid
... | exhausted e = stopped e

pick : ∀ {Γ T} budget (g : Valid Γ) (target : Formed Γ T) → ScopeChain Γ →
       Attempt (Σ Term (λ t → Γ ⊢ t ∶ T))
pick budget g target scopes = andThen (firstRegistered budget g target (scopes ∷ [])) λ where
  nothing → invalid
  (just choice) → done choice

-- The type constraints in the linked-fields example follow from ordinary applications.
arrow : Term → Term → Term
arrow A B = Pi A (ren suc B)

applyArrow : ∀ {Γ f x A B} → Γ ⊢ f ∶ arrow A B → Γ ⊢ x ∶ A → Γ ⊢ App f x ∶ B
applyArrow {x = x} {B = B} f t with apply′ f t
... | p rewrite dropRaised x B = p

argumentAt : ∀ {Γ f x A B R i} → Γ ⊢ A ∶ U i → Γ ⊢ f ∶ Pi A B →
             Γ ⊢ App f x ∶ R → Γ ⊢ x ∶ A
argumentAt a f call with callParts call
... | p = convert (Applied.operand′ p) a (Rules.left (localPiInjective (unique (Applied.operator p) f)))

-- If a selector requires D, both arguments of any homogeneous binary function
-- must check at its carrier T, and D must convert to T.
linked-call : ∀ {Γ g select x y T D B R i j} → Γ ⊢ T ∶ U i → Γ ⊢ g ∶ arrow T (arrow T T) →
              Γ ⊢ D ∶ U j → Γ ⊢ select ∶ Pi D B → Γ ⊢ App select (App (App g x) y) ∶ R →
              Both (Γ ⊢ x ∶ T) (Both (Γ ⊢ y ∶ T) (In (env Γ) D T))
linked-call t g d select call =
  let binary = argumentAt d select call
      x = argumentAt t g (Applied.operator (callParts binary))
      partial = applyArrow g x
      y = argumentAt t partial binary
  in both x (both y (unique binary (applyArrow partial y)))

-- Once a later call requires that type, use it as the lookup target.
defaultAtDomain : ∀ {Γ} → Nat → (g : Valid Γ) → ScopeChain Γ →
                  Term → Attempt (Σ Term (λ _ → Term))
defaultAtDomain fuel g scopes f =
  andThen (Using.inspect (WithBudget.service fuel) (Rules.functionOf g (Rules.infer g f))) λ { (D , _ , typed) →
    let domain = Rules.left (productParts (Formed.formation (typeFormed g typed)))
    in andThen (pick fuel g domain scopes) λ { (v , _) → done (D , v) } }

module Cases where
  -- Two distinct small types and one value of each. They stand for Nat, U8, 37, and 17.
  module G = Defaults.Cases.Generic
  Γ = G.Γ
  nat = var 3
  byte = var 2
  natValue = var 1
  byteValue = var 0
  scopes : List (List (Defaults.Entry Γ))
  scopes = (Defaults.entry 3 (skipP (skipP (skipP hereP))) ∷ G.x ∷ G.y ∷ []) ∷ []
  schema = labelled 10 (U 0) ∷ labelled 20 (var 0) ∷ labelled 30 (var 1) ∷ []
  concrete = labelled 10 (U 0) ∷ labelled 20 (var 4) ∷ labelled 30 (var 5) ∷ []

  -- The scope at item has no field bindings. At copy, item is the nearest local.
  withItem : Term → Term → Written
  withItem A call = add (add start 20 A call) 30 (ren suc A) (var 0)

  packet : (A : Term) → Γ ⊢ A ∶ U 0 → Attempt Written
  packet A a = andThen (pick 0 G.okΓ (atLevel 0 a) scopes) λ { (x , _) →
    done (add (withItem A (App (App poly A) x)) 10 (U 0) (ren suc (ren suc byte))) }

  -- The type field's initializer supplies the constrained carrier. In synthesis
  -- the unresolved type hole first consults the registration at U 0.
  expected = packet byte (Formed.formation G.atB)
  inferred = andThen (pick 0 G.okΓ (atLevel 1 (universe′ 0)) scopes)
                     (λ { (A , a) → packet A a })

  normalize : Context → Nat → Term → Attempt Term
  normalize Δ fuel t with next (env Δ) t
  ... | halt _ = done t
  ... | advance {u} _ with fuel
  ...   | zero = pending
  ...   | suc n = normalize Δ n u

  observe : Context → List Field → Attempt Written → Attempt (Σ Term (λ _ → Term))
  observe Δ declaration fields = andThen fields λ bs →
    andThen (projectWritten 12 Δ declaration bs 30) λ r →
    andThen (normalize Δ 12 (Result.type r)) λ T →
    andThen (normalize Δ 12 (Result.code r)) λ v → done (T , v)

  constrained : observe Γ schema expected ≡ done (byte , byteValue)
  constrained = refl

  synthesized : observe Γ concrete inferred ≡ done (nat , natValue)
  synthesized = refl

  -- Committing the inner definition first leaves an actual Nat in a byte field.
  boundNat = Let nat (App (App poly nat) natValue) (var 0)
  withBoundNat = add (withItem byte boundNat) 10 (U 0) (ren suc (ren suc byte))
  fixed-local : observe Γ schema (done withBoundNat) ≡ invalid
  fixed-local = refl

  -- item = identity 0 _ _; A = selector item; copy = item
  -- Infer the selector in the enclosing scope, where item is still unknown.
  selectDefault : Nat → Term → Attempt Written
  selectDefault fuel selector =
    andThen (defaultAtDomain fuel G.okΓ scopes selector) λ { (D , v) →
      let item = add start 20 D (App (App poly D) v)
          carrier = add item 10 (U 0) (App (ren suc selector) (var 0))
      in done (add carrier 30 (ren suc (ren suc D)) (var 1)) }

  selector : Term → Term → Term
  selector D T = Lam D (U 0) (ren suc T)

  chosenByDomain : Term → Attempt (Σ Term (λ _ → Term))
  chosenByDomain f = observe Γ schema (selectDefault 12 f)

  byte-by-domain : chosenByDomain (selector byte byte) ≡ done (byte , byteValue)
  byte-by-domain = refl

  nat-by-domain : chosenByDomain (selector nat nat) ≡ done (nat , natValue)
  nat-by-domain = refl

  byteAlias = Let (U 0) byte (var 0)
  unfinished-domain : selectDefault 0 (selector byteAlias byte) ≡ pending
  unfinished-domain = refl

  reduced-domain : chosenByDomain (selector byteAlias byte) ≡ done (byte , byteValue)
  reduced-domain = refl

  wrong-result : chosenByDomain (selector byte nat) ≡ invalid
  wrong-result = refl

  nonfunction : chosenByDomain byteValue ≡ invalid
  nonfunction = refl

  -- Extend the context with another byte (the literal 7) and an opaque selector.
  Δ = param (param Γ byte) (Pi (var 3) (U 0))
  B = var 4
  seven = var 1

  usingSelector : Term → Written
  usingSelector f =
    let first = add start 20 B seven
        carrier = add first 10 (U 0) (App (ren suc f) (var 0))
    in add carrier 30 (ren suc (ren suc B)) (var 1)

  constant-byte : observe Δ schema (done (usingSelector (Lam B (U 0) (var 5)))) ≡ done (B , seven)
  constant-byte = refl

  opaque-selector : observe Δ schema (done (usingSelector (var 0))) ≡ invalid
  opaque-selector = refl

  constant-nat : observe Δ schema (done (usingSelector (Lam B (U 0) (var 6)))) ≡ invalid
  constant-nat = refl

module LinkedFields where
  open Cases using (Γ; nat; byte; natValue; byteValue; schema; observe; selector)
  module G = Cases.G

  -- The fresh parameter stands for the literal after it has checked as a byte.
  Δ = param Γ byte
  valid = param✓ G.okΓ (Formed.formation G.atB)
  byte′ = ren suc byte
  nat′ = ren suc nat
  seven = var 0
  scopes : List (List (Defaults.Entry Δ))
  scopes = (Defaults.entry 2 (skipP (skipP hereP)) ∷ Defaults.entry 1 (skipP hereP) ∷ []) ∷ []

  -- right T x y = y
  rightAtT = Pi (var 0) (Pi (var 1) (var 2))
  right = Lam (U 0) rightAtT (Lam (var 0) (Pi (var 1) (var 2)) (Lam (var 1) (var 2) (var 0)))

  fields : Term → Term → Term → Term → Written
  fields T item fallback select =
    let first = add start 20 T item
        call = App (App (App right (ren suc T)) (var 0)) (ren suc fallback)
        copy = add first 30 (ren suc T) call
    in add copy 10 (U 0) (App (ren (fromOuter copy) select) (var 0))

  byteSelector = selector byte′ byte′
  linked : Term → Term → Attempt Written
  linked select item =
    andThen (defaultAtDomain 12 valid scopes select) λ { (D , v) → done (fields D item v select) }

  linked-byte : observe Δ schema (linked byteSelector seven) ≡ done (byte′ , ren suc byteValue)
  linked-byte = refl

  ignored-first-argument : observe Δ schema (linked byteSelector (ren suc natValue)) ≡ invalid
  ignored-first-argument = refl

  wrong-carrier-result : observe Δ schema (linked (selector byte′ nat′) seven) ≡ invalid
  wrong-carrier-result = refl

  -- With inferred Nat fields, the later selector call itself is ill typed.
  inferred-fields = fields nat′ (ren suc natValue) (ren suc natValue) byteSelector
  inferred-selector : Using.inspect (WithBudget.service 12)
    (Rules.validateContext (scope Δ inferred-fields)) ≡ invalid
  inferred-selector = refl

module CompetingDefaults where
  open Cases using (Γ; nat; byte; scopes)
  module G = Cases.G
  natName byteName : Defaults.Entry Γ
  natName = Defaults.entry 3 (skipP (skipP (skipP hereP)))
  byteName = Defaults.entry 2 (skipP (skipP hereP))
  preferNat preferByte : ScopeChain Γ
  preferNat = (natName ∷ []) ∷ scopes
  preferByte = (byteName ∷ []) ∷ scopes

  carrier : List (ScopeChain Γ) → Attempt (Maybe Term)
  carrier holes = andThen (firstRegistered 12 G.okΓ (atLevel 1 (universe′ 0)) holes) λ where
    nothing → done nothing
    (just (T , _)) → done (just T)

  item-first : carrier (preferByte ∷ preferNat ∷ scopes ∷ []) ≡ done (just byte)
  item-first = refl

  copy-first : carrier (preferNat ∷ preferByte ∷ scopes ∷ []) ≡ done (just nat)
  copy-first = refl

  first-ineligible : carrier ([] ∷ preferNat ∷ []) ≡ done (just nat)
  first-ineligible = refl

  no-matching-registration : carrier ([] ∷ [] ∷ []) ≡ done nothing
  no-matching-registration = refl

module OwnedFields where
  -- Nearest inputs are h, pass, tag, H, Tag. Use key 0 for mark and 1 for owner.
  tagType = var 4
  handleType = var 3
  readTag = App (var 2) (var 0)
  move = App (var 1) (var 0)
  declaration = labelled 0 tagType ∷ labelled 1 (ren suc handleType) ∷ []

  readFirst = add (add start 0 tagType readTag) 1 (ren suc handleType) (ren suc move)
  movedFirst = add start 1 handleType move
  readOld = add movedFirst 0 (ren suc tagType) (ren suc readTag)
  readNew = add movedFirst 0 (ren suc tagType) (App (var 3) (var 0))

  project = projectWritten 6 H.context declaration
  runUsage : Written → Attempt H.Usage
  runUsage fields = andThen (project fields 1) λ r →
    done (H.usage (H.handle ∷ H.transferFn ∷ H.borrowFn ∷ []) (H.atBinding 0) (Result.typed r))

  -- Closing the local definitions gives the same two field terms in either order.
  fieldValue : Written → Nat → Attempt Term
  fieldValue fields k = andThen (project fields k) (λ p → done (Result.value p))
  old-mark : fieldValue readOld 0 ≡ done readTag
  old-mark = refl
  first-mark : fieldValue readFirst 0 ≡ done readTag
  first-mark = refl
  old-owner : fieldValue readOld 1 ≡ done move
  old-owner = refl
  first-owner : fieldValue readFirst 1 ≡ done move
  first-owner = refl

  read-before-move : runUsage readFirst ≡ done H.transferred
  read-before-move = refl
  spent-owner : runUsage readOld ≡ done H.unavailable
  spent-owner = refl
  current-owner : runUsage readNew ≡ done H.transferred
  current-owner = refl
