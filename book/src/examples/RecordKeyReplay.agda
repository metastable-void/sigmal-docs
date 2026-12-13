{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordKeyReplay where

open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import FunctionTerms using (Nat; zero; suc; List; []; _∷_; _≡_; refl; cong; sym; _∙_; Term; var; Pi; App)
open import FunctionConversion using (U)
open import FunctionTyping using (Context; nil)
open import FunctionChecking using (Decide; yes; no)
open import FunctionNormalization using (natEq; absurd)
open import IntegerConversions using (justValue)
open import SequenceLiterals using (module Lists)
open Lists using (_++_)
open import RecordFieldComparison using (Field; labelled; Attempt; invalid; pending; done; andThen; compare)
open import ClosedSymbols using (Key; Input; text; bytes; local; natural; replay; Represents; readBack; module Compare)

data Member {K : Set} (k : K) : List K → Set where
  here : ∀ {ks} → Member k (k ∷ ks)
  later : ∀ {h ks} → Member k ks → Member k (h ∷ ks)

onLeft : ∀ {K} {k : K} {xs} ys → Member k xs → Member k (xs ++ ys)
onLeft ys here = here
onLeft ys (later p) = later (onLeft ys p)

onRight : ∀ {K} {k : K} xs {ys} → Member k ys → Member k (xs ++ ys)
onRight [] p = p
onRight (_ ∷ xs) p = later (onRight xs p)

data Entry (K : Set) : Set where
  fieldAt : K → Term → Entry K

names : ∀ {K} → List (Entry K) → List K
names [] = []
names (fieldAt k _ ∷ fields) = k ∷ names fields

module Labels {K : Set} (same : (x y : K) → Decide (x ≡ y)) where
  private
    countBefore : List K → K → Nat
    countBefore [] k = 0
    countBefore (h ∷ ks) k with same k h
    ... | yes _ = 0
    ... | no _ = suc (countBefore ks k)

  -- Only a key known to occur in this table can receive a number.
  slot : ∀ {table k} → Member k table → Nat
  slot {table} {k} _ = countBefore table k

  atSlot : List K → Nat → Maybe K
  atSlot [] _ = nothing
  atSlot (h ∷ ks) zero = just h
  atSlot (h ∷ ks) (suc i) = atSlot ks i

  recover : ∀ {k table} (p : Member k table) → atSlot table (slot p) ≡ just k
  recover {k} here with same k k
  ... | yes _ = refl
  ... | no bad = absurd (bad refl)
  recover {k} (later {h} p) with same k h
  ... | yes refl = refl
  ... | no _ = recover p

  sameSlot : ∀ {k j table} (p : Member k table) (q : Member j table) →
             slot p ≡ slot q → k ≡ j
  sameSlot {table = table} p q eq =
    justValue (sym (recover p) ∙ (cong (atSlot table) eq ∙ recover q))

  sameKey : ∀ {k table} (p q : Member k table) → slot p ≡ slot q
  sameKey p q = refl

  lower : ∀ {table} (fs : List (Entry K)) →
          (∀ {k} → Member k (names fs) → Member k table) → List Field
  lower [] into = []
  lower (fieldAt k t ∷ fs) into =
    labelled (slot (into here)) t ∷ lower fs (λ m → into (later m))

  compareCheckedKeys : Nat → Context → List (Entry K) → List (Entry K) → Attempt Bool
  compareCheckedKeys fuel Γ xs ys =
    compare fuel Γ (lower xs (onLeft (names ys))) (lower ys (onRight (names xs)))

readFields : ∀ {R S} → (R → Attempt S) → List (Entry (Input R)) → Attempt (List (Entry (Key S)))
readFields load [] = done []
readFields load (fieldAt k t ∷ fs) = andThen (replay load k) λ key →
  andThen (readFields load fs) λ rest → done (fieldAt key t ∷ rest)

replayed : ∀ {R S} (load : R → Attempt S) xs {fs k} → readFields load xs ≡ done fs →
           Member k (names xs) → Σ (Key S) λ key → replay load k ≡ done key
replayed load [] ok ()
replayed load (fieldAt k t ∷ xs) ok m with replay load k in key | readFields load xs in rest | ok
... | invalid | _ | ()
... | pending | _ | ()
... | done _ | invalid | ()
... | done _ | pending | ()
... | done x | done _ | _ with m
...   | here = x , key
...   | later p = replayed load xs rest p

records : ∀ {L R S} → ((x y : S) → Decide (x ≡ y)) → Nat → Context →
          (L → Attempt S) → (R → Attempt S) →
          List (Entry (Input L)) → List (Entry (Input R)) → Attempt Bool
records siteEqual fuel Γ left right xs ys = andThen (readFields left xs) λ first →
  andThen (readFields right ys) λ second →
    Labels.compareCheckedKeys (Compare.equal siteEqual) fuel Γ first second

-- Different producer tables can encode the same declarations using different references.
data RepresentsFields {R S : Set} (load : R → Attempt S) :
                      List (Entry (Input R)) → List (Entry (Key S)) → Set where
  empty : RepresentsFields load [] []
  next : ∀ {k key t fs fields} → Represents load k key → RepresentsFields load fs fields →
         RepresentsFields load (fieldAt k t ∷ fs) (fieldAt key t ∷ fields)

fieldsBack : ∀ {R S} {load : R → Attempt S} {xs fs} →
             RepresentsFields load xs fs → readFields load xs ≡ done fs
fieldsBack empty = refl
fieldsBack (next p ps) rewrite readBack p | fieldsBack ps = refl

fromRepresentations : ∀ {L R S} (same : (x y : S) → Decide (x ≡ y)) fuel Γ
                      {left : L → Attempt S} {right : R → Attempt S} {xs ys fs gs} →
                      RepresentsFields left xs fs → RepresentsFields right ys gs →
                      records same fuel Γ left right xs ys ≡
                      Labels.compareCheckedKeys (Compare.equal same) fuel Γ fs gs
fromRepresentations same fuel Γ p q rewrite fieldsBack p | fieldsBack q = refl

module Cases where
  left right : Nat → Attempt Nat
  left 0 = done 7
  left 1 = done 9
  left _ = invalid
  right 0 = done 9
  right 1 = done 7
  right 2 = done 7
  right 3 = pending
  right _ = invalid

  check = records natEq 0 nil left right

  row : Input Nat → List (Entry (Input Nat))
  row key = fieldAt key (U 0) ∷ []

  same-number-different-site : check (row (local 0)) (row (local 0)) ≡ done false
  same-number-different-site = refl

  different-number-same-site : check (row (local 0)) (row (local 1)) ≡ done true
  different-number-same-site = refl

  -- The second telescope defines the same key twice even though it uses two distinct slots.
  duplicate : check (row (local 0)) (fieldAt (local 2) (U 0) ∷ row (local 1)) ≡ invalid
  duplicate = refl

  unknown : check (row (local 0)) (row (local 3)) ≡ pending
  unknown = refl

  malformed : check [] (row (bytes (256 ∷ []))) ≡ invalid
  malformed = refl

  -- One field stores a type A. Another stores a function of type A -> A.
  maker : Input Nat
  maker = text (109 ∷ [])
  makeRow : Input Nat → List (Entry (Input Nat))
  makeRow k = fieldAt k (U 0) ∷ fieldAt maker (Pi (var 0) (var 1)) ∷ []

  dependent : check (makeRow (local 0)) (makeRow (local 1)) ≡ done true
  dependent = refl

  -- A third field lets the function refer to two different types.
  pairRow : Input Nat → Input Nat → Term → List (Entry (Input Nat))
  pairRow a b f = fieldAt a (U 0) ∷ fieldAt b (U 0) ∷ fieldAt maker f ∷ []

  -- Exchanging two keys preserves the independent row but changes which field m uses.
  twoTypes = fieldAt (local 0) (U 0) ∷ row (local 1)

  same-record : check twoTypes twoTypes ≡ done true
  same-record = refl

  byPosition = pairRow (local 0) (local 1) (Pi (var 1) (var 1))
  byKey = pairRow (local 0) (local 1) (Pi (var 0) (var 2))

  same-positions : check byPosition byPosition ≡ done false
  same-positions = refl

  same-keys : check byPosition byKey ≡ done true
  same-keys = refl

  original = pairRow (local 0) (natural 7) (Pi (var 1) (var 1))
  exchanged = pairRow (natural 7) (local 1) (Pi (var 0) (var 2))
  wrong = pairRow (natural 7) (local 1) (Pi (var 1) (var 1))

  exchanged-keys : check original exchanged ≡ done true
  exchanged-keys = refl

  changed-dependency : check original wrong ≡ done false
  changed-dependency = refl

  open RecordFieldComparison.Cases using (Γ)

  withFamily : Input Nat → Input Nat → Term → List (Entry (Input Nat))
  withFamily k j family = fieldAt k (var 2) ∷ fieldAt j (App family (var 0)) ∷ []

  compareFamily : Nat → Term → Attempt Bool
  compareFamily fuel family = records natEq fuel Γ left right
    (withFamily (local 0) maker family) (withFamily maker (local 1) family)

  needs-reduction : compareFamily 1 (var 1) ≡ pending
  needs-reduction = refl

  constant-family : compareFamily 2 (var 1) ≡ done true
  constant-family = refl

  opaque-family : compareFamily 2 (var 2) ≡ done false
  opaque-family = refl

module SelectedRows where
  open import SequenceLiterals using (scalar; yes)
  open import FunctionTyping using (param)
  open import RecordLiteralChecking using (project; Projection)
  module Keys = Labels (Compare.equal natEq)

  tagKey sizeKey zeroKey : Key Nat
  tagKey = text (scalar 116 yes ∷ scalar 97 yes ∷ scalar 103 yes ∷ [])
  sizeKey = text (scalar 115 yes ∷ scalar 105 yes ∷ scalar 122 yes ∷ scalar 101 yes ∷ [])
  zeroKey = natural 0

  data Slot : Key Nat → Set where
    named : Slot sizeKey
    numbered : Slot zeroKey

  -- Outer context, newest first: n : N, flag : B, N : U 0, B : U 0.
  carriers = param (param nil (U 0)) (U 0)
  Γ = param (param carriers (var 1)) (var 1)

  shape : Key Nat → List (Entry (Key Nat))
  shape k = fieldAt tagKey (var 3) ∷ fieldAt k (var 3) ∷ []

  -- The second field type sees the first binder. Both initializers use Γ.
  readPacked : Key Nat → Attempt Term
  readPacked k = andThen (project 0 Γ fields values selected) (λ p → done (Projection.value p))
    where
    table = tagKey ∷ k ∷ []
    fields = Keys.lower {table = table} (shape k) (λ m → m)
    entries = fieldAt tagKey (var 1) ∷ fieldAt k (var 0) ∷ []
    values = Keys.lower {table = table} entries (λ m → m)
    selected = Keys.slot {table = table} {k = k} (later here)

  field-value : ∀ {k} → Slot k → readPacked k ≡ done (var 0)
  field-value named = refl
  field-value numbered = refl

  different-rows : Keys.compareCheckedKeys 0 Γ (shape sizeKey) (shape zeroKey) ≡ done false
  different-rows = refl

  duplicate : readPacked tagKey ≡ invalid
  duplicate = refl

  -- Each branch uses one of the two checked field layouts above.
  record Payload (fieldKey : Key Nat) : Set where
    constructor payload
    field tag : Bool
          value : Nat

  Row : ∀ {k} → Slot k → Set
  Row named = Payload sizeKey
  Row numbered = Payload zeroKey

  pack : ∀ {k} → Nat → (s : Slot k) → Row s
  pack n named = payload true n
  pack n numbered = payload true n

  read : ∀ {k} (s : Slot k) → Row s → Nat
  read named = Payload.value
  read numbered = Payload.value

  round-trip : ∀ {k} n (s : Slot k) → read s (pack n s) ≡ n
  round-trip n named = refl
  round-trip n numbered = refl

module ComputedLabels where
  open SelectedRows using (sizeKey; readPacked)

  fixed : Key Nat → Key Nat
  fixed _ = sizeKey

  byCase : Bool → Key Nat
  byCase true = sizeKey
  byCase false = sizeKey

  same : ∀ b → sizeKey ≡ byCase b
  same true = refl
  same false = refl

  readAt : ∀ k → sizeKey ≡ k → Attempt Term
  readAt .sizeKey refl = readPacked sizeKey

  direct : ∀ (f : Key Nat → Key Nat) k → readPacked (fixed (f k)) ≡ done (var 0)
  direct f k = refl

  proved : ∀ b → readAt (byCase b) (same b) ≡ done (var 0)
  proved true = refl
  proved false = refl

  -- In the finite function checker, keep Sym and size as outer assumptions.
  -- The derivation of the function body works for any supplied size key.
  module InputTyping where
    open import FunctionTerms using (Lam)
    open import FunctionTyping using (param; env; Reduce; betaR)
    open import FunctionNormalization using (module WithBudget; outcome; accepted; rejected)

    -- Context in declaration order: Sym : U 0, size : Sym, f : Sym → Sym, k : Sym.
    keys = param (param nil (U 0)) (var 0)
    Γ = param (param keys (Pi (var 1) (var 2))) (var 2)

    ignore = Lam (var 3) (var 4) (var 3)
    candidate = App ignore (App (var 1) (var 0))
    malformed = App ignore (App (var 1) (U 0))

    erases : ∀ arg → Reduce (env Γ) (App ignore arg) (var 2)
    erases arg = betaR

    checks : outcome (WithBudget.replay 0 Γ (var 3) candidate) ≡ accepted
    checks = refl

    rejects : outcome (WithBudget.replay 0 Γ (var 3) malformed) ≡ rejected
    rejects = refl
