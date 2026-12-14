{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module PreludeReplay where

open import Agda.Builtin.Bool using (Bool; true; false)
open import FunctionTerms
open import FunctionConversion using (U; _⇒_; beta; stay)
open import FunctionTyping using (Context; nil; param; Valid; _⊢_∶_; typeFormed)
open import Agda.Builtin.Sigma using (_,_)
open import FunctionChecking using (yes; no; incomplete; Conversion; module Rules)
open import FunctionNormalization using (natEq; bounded; complete; exhausted; compareAnswers; module WithNormalForms; module WithBudget;
                                   Outcome; outcome; accepted; rejected)
open import RecordFieldComparison using (Field; labelled; Attempt; done; invalid; pending; stopped; andThen;
                                         decision; module Using)
open import RecordLiteralChecking using (project; Projection; Projections; projectionsIn)
open import NominalWrapperReplay using (acceptsType)

-- Labels 0 through 12 stand for the already resolved ASCII keys in Prelude.
-- Under a function binder its result refers one slot further out.
arrow : Nat → Nat → Term
arrow domain codomain = Pi (var domain) (var (suc codomain))

carrier : Nat → Field
carrier k = labelled k (U 0)

schema : List Field
schema =
  carrier 0 ∷ carrier 1 ∷ carrier 2 ∷ carrier 3 ∷ carrier 4 ∷ -- Nat, Int, Rat, Bool, Unit
  labelled 5 (var 0) ∷                                     -- unit : Unit
  carrier 6 ∷ carrier 7 ∷ carrier 8 ∷ carrier 9 ∷            -- Sym, Text, ByteString, CString
  labelled 10 (arrow 2 3) ∷                                 -- TextSym : Text -> Sym
  labelled 11 (arrow 10 4) ∷                                -- NatSym : Nat -> Sym
  labelled 12 (arrow 3 5) ∷ []                              -- BytesSym : ByteString -> Sym

-- The profile supplies its checked declarations independently of the row.
-- Its eight carrier parameters, oldest first, are Nat, Int, Rat, Unit,
-- Sym, Text, ByteString and CString. Bool is an applied family below.
smallTypes : Nat → Context
smallTypes zero = nil
smallTypes (suc n) = param (smallTypes n) (U 0)

withBytes = param (smallTypes 8) (arrow 1 3)
withNat   = param withBytes (arrow 8 4)
withText  = param withNat (arrow 4 5)
withUnit  = param withText (var 7)

-- D : Sym -> U 0 and two distinct resolved brand keys are the nearest slots.
withFamily = param withUnit (Pi (var 7) (U 0))
withStandardKey = param withFamily (var 8)
Γ = param withStandardKey (var 9)
standardBool = App (var 2) (var 1)
otherBool = App (var 2) (var 0)

reference : Nat → Nat → Field
reference k i = labelled k (var i)

-- Expected values are independent references in Γ, keyed by their export names.
official : List Field
official = reference 0 14 ∷ reference 1 13 ∷ reference 2 12 ∷ labelled 3 standardBool ∷
           reference 4 11 ∷ reference 5 3 ∷ reference 6 10 ∷ reference 7 9 ∷
           reference 8 8 ∷ reference 9 7 ∷ reference 10 4 ∷ reference 11 5 ∷ reference 12 6 ∷ []

replace : Nat → Term → List Field → List Field
replace k v [] = []
replace k v (f@(labelled j _) ∷ fs) with natEq k j
... | yes _ = labelled j v ∷ fs
... | no _ = f ∷ replace k v fs

-- Projecting Bool checks the schema, exact keys and every initializer first.
boolField : List Field → Attempt Term
boolField fs = andThen (project 4 Γ schema fs 3) (λ p → done (Projection.value p))

-- A separate client expects the profile's Bool. Its parameter type stays
-- fixed when the resolver supplies another record.
client : Nat → List Field → Attempt Bool
client fuel fs = andThen (boolField fs) (λ B → acceptsType fuel Γ B standardBool)

alias = replace 3 (Let (U 0) standardBool (var 0)) official
copy = replace 3 otherBool official

standard-checks : client 0 official ≡ done true
standard-checks = refl

alias-needs-reduction : client 0 alias ≡ pending
alias-needs-reduction = refl

alias-checks : client 1 alias ≡ done true
alias-checks = refl

copy-fits-schema : boolField copy ≡ done otherBool
copy-fits-schema = refl

copy-fails-client : client 1 copy ≡ done false
copy-fails-client = refl

-- Putting TextSym in the NatSym slot violates the dependent signature.
wrong-constructor : boolField (replace 11 (var 4) official) ≡ invalid
wrong-constructor = refl

-- Substituting CString for ByteString also fails at the existing BytesSym.
wrong-byte-carrier : boolField (replace 8 (var 7) official) ≡ invalid
wrong-byte-carrier = refl

extra-field : boolField (labelled 13 standardBool ∷ official) ≡ invalid
extra-field = refl

module ExportValues where
  sameValue : ∀ {Δ t u A B} → Nat → Valid Δ → Δ ⊢ t ∶ A → Δ ⊢ u ∶ B → Attempt Bool
  sameValue fuel g p q with Conversion.compare (WithNormalForms.conversion (WithBudget.service fuel))
                              g (typeFormed g p) (typeFormed g q)
  ... | no _ = done false
  ... | incomplete e = stopped e
  ... | yes _ with bounded fuel g p | bounded fuel g q
  ...   | exhausted e | _ = stopped e
  ...   | complete _ | exhausted e = stopped e
  ...   | complete left | complete right with compareAnswers left right
  ...     | yes _ = done true
  ...     | no _ = done false

  -- Both the input layout and all its initializers have already checked.
  -- Retrieve actual values by key; expected terms refer to the profile context.
  comparisons : ∀ {Δ fs} → Nat → Valid Δ → Projections Δ fs → List Field → Attempt (List Bool)
  comparisons fuel g get [] = done []
  comparisons fuel g get (labelled k expected ∷ rest) =
    andThen (get k) λ actual →
    andThen (decision (WithBudget.infer 4 g expected)) λ { (_ , typed) →
    andThen (sameValue fuel g (Projection.typing actual) typed) λ agrees →
    andThen (comparisons fuel g get rest) λ later → done (agrees ∷ later) }

  inspectAgainst : Context → List Field → Nat → List Field → Attempt (List Bool)
  inspectAgainst Δ expected fuel fs =
    andThen (Using.inspect (WithBudget.service 4) (Rules.validateContext Δ)) λ g →
    andThen (projectionsIn 4 g schema fs) λ get → comparisons fuel g get expected

  inspect : Nat → List Field → Attempt (List Bool)
  inspect = inspectAgainst Γ official

  swappedTypes = replace 8 (var 14) (replace 0 (var 8) official)
  swapped = replace 12 (var 5) (replace 11 (var 6) swappedTypes)

  -- Keys 0, 8, 11 and 12 are Nat, ByteString, NatSym and BytesSym.
  verdicts : Bool → Bool → Bool → Bool → List Bool
  verdicts n b ns bs = n ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷
                       b ∷ true ∷ true ∷ ns ∷ bs ∷ []

  unchanged : inspect 0 official ≡ done (verdicts true true true true)
  unchanged = refl

  exchangeEntries : List Field → List Field
  exchangeEntries (x ∷ y ∷ rest) = y ∷ x ∷ rest
  exchangeEntries fields = fields

  stored-in-another-order : inspect 0 (exchangeEntries official) ≡ done (verdicts true true true true)
  stored-in-another-order = refl

  transparent-alias : inspect 1 alias ≡ done (verdicts true true true true)
  transparent-alias = refl

  needs-reduction : inspect 0 alias ≡ pending
  needs-reduction = refl

  unpaired : inspect 1 swappedTypes ≡ invalid
  unpaired = refl

  exchanged : inspect 1 swapped ≡ done (verdicts false false false false)
  exchanged = refl

  functions : List Field → Attempt (List Term)
  functions fs = andThen (project 4 Γ schema fs 11) λ n →
    andThen (project 4 Γ schema fs 12) λ b → done (Projection.value n ∷ Projection.value b ∷ [])

  exchanged-maps : functions swapped ≡ done (var 6 ∷ var 5 ∷ [])
  exchanged-maps = refl

  -- Return the same local brand on every call at the right function type.
  constantKey = Lam (var 14) (var 11) (var 2)
  changed-map : inspect 1 (replace 11 constantKey official) ≡ done (verdicts true true false true)
  changed-map = refl

  forwarding = Lam (var 14) (var 11) (App (var 6) (var 0))
  unapplied : inspect 1 (replace 11 forwarding official) ≡ done (verdicts true true false true)
  unapplied = refl

  applied : ∀ x → App forwarding x ⇒ App (var 5) x
  applied x = beta (stay (App (var 6) (var 0))) (stay x)

  -- In Γ′, assume P : D -> U 0 and witness : P original. The client
  -- returns witness at P selected. P is an arbitrary caller-supplied family.
  useWitness : Context → Term → Term → Term → Outcome
  useWitness Γ′ D original selected =
    outcome (WithBudget.replay 4 withWitness expected (var 0))
    where
    withP       = param Γ′ (Pi D (U 0))
    withWitness = param withP (App (var 0) (ren suc original))
    expected    = App (var 1) (ren suc (ren suc selected))

  atFunction : Term → Outcome
  atFunction = useWitness Γ (arrow 14 10) (var 5)

  atKey : Term → Outcome
  atKey selected = useWitness (param Γ (var 14)) (var 11)
    (App (var 6) (var 0)) (App (ren suc selected) (var 0))

  clientAt : (Term → Outcome) → List Field → Attempt Outcome
  clientAt use fs = andThen (project 4 Γ schema fs 11) λ fieldValue →
    done (use (Projection.value fieldValue))

  sameFunction = replace 11 (Let (arrow 14 10) (var 5) (var 0)) official
  forwarded    = replace 11 forwarding official

  alias-as-index : clientAt atFunction sameFunction ≡ done accepted
  alias-as-index = refl

  alias-key-as-index : clientAt atKey sameFunction ≡ done accepted
  alias-key-as-index = refl

  forwarded-key-as-index : clientAt atKey forwarded ≡ done accepted
  forwarded-key-as-index = refl

  forwarded-function-as-index : clientAt atFunction forwarded ≡ done rejected
  forwarded-function-as-index = refl

  constant-key-as-index : clientAt atKey (replace 11 constantKey official) ≡ done rejected
  constant-key-as-index = refl

  -- With n at the type projected from the input, check the operand of a
  -- universe expression against the independently supplied Nat in Γ.
  levelOperand : List Field → Attempt Outcome
  levelOperand fs = andThen (project 4 Γ schema fs 0) λ N →
    done (outcome (WithBudget.replay 2 (param Γ (Projection.value N)) (var 15) (var 0)))

  nat-operand : levelOperand official ≡ done accepted
  nat-operand = refl

  byte-operand : levelOperand swapped ≡ done rejected
  byte-operand = refl

-- A client that constructs and matches its own family's True observes 23
-- with either brand. Only the independently typed client above distinguishes them.
module SameBranches where
  open import DependentReductions using (module StandardFlags)
  open StandardFlags using (Site; FlagAt)

  readFlag : (s : Site) → FlagAt s → Nat
  readFlag s FlagAt.False = 0
  readFlag s FlagAt.True = 23

  both-brands : (s : Site) → readFlag s FlagAt.True ≡ 23
  both-brands s = refl
