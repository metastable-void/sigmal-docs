{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordFieldComparison where

open import Agda.Builtin.Bool using (Bool; true; false)
open import FunctionTerms
open import FunctionConversion using (U)
open import FunctionTyping using (Context; nil; param; local; Valid; param✓; Formed; atLevel)
open import FunctionChecking using (Judgment; yes; no; incomplete; module Requests; module Rules)
open import FunctionNormalization using (Answer; Work; Budget; limit; module WithBudget; module WithNormalForms;
                                         complete; exhausted; natEq; termEq)

-- Keys are distinct natural labels for resolved symbols in this example.
data Field : Set where
  labelled : Nat → Term → Field

key : Field → Nat
key (labelled label _) = label

contains : Nat → List Nat → Bool
contains k [] = false
contains k (j ∷ js) with natEq k j
... | yes _ = true
... | no _ = contains k js

keys : List Field → List Nat
keys [] = []
keys (f ∷ fs) = key f ∷ keys fs

included : List Nat → List Nat → Bool
included [] ys = true
included (x ∷ xs) ys with contains x ys
... | true = included xs ys
... | false = false

data Result (E P : Set) : Set where
  invalid : Result E P
  stopped : E → Result E P
  done : P → Result E P

Attempt = Result Budget
pattern pending = stopped limit

andThen : ∀ {E P Q} → Result E P → (P → Result E Q) → Result E Q
andThen invalid f = invalid
andThen (stopped e) f = stopped e
andThen (done x) f = f x

decision : ∀ {E P} → Judgment E P → Result E P
decision (yes p) = done p
decision (no _) = invalid
decision (incomplete e) = stopped e

normalValue : ∀ {E Γ t i} → Work E (Answer Γ t i) → Result E Term
normalValue (complete a) = done (Answer.value a)
normalValue (exhausted e) = stopped e

-- The next field is checked in the context of all preceding fields.
data Telescope (Γ : Context) : Set where
  end : Telescope Γ
  bind : (k : Nat) {A : Term} → Formed Γ A → Telescope (param Γ A) → Telescope Γ

-- In a normalized field type, odd free indices identify field keys.
-- Even free indices identify positions in the shared enclosing context.
double : Nat → Nat
double zero = zero
double (suc i) = suc (suc (double i))

data Reference : Set where
  outerSlot fieldKey : Nat → Reference

resolve : List Nat → Nat → Reference
resolve [] i = outerSlot i
resolve (label ∷ earlier) zero = fieldKey label
resolve (label ∷ earlier) (suc i) = resolve earlier i

encode : Reference → Nat
encode (outerSlot i) = double i
encode (fieldKey label) = suc (double label)

decode : Nat → Reference
decode 0 = outerSlot 0
decode 1 = fieldKey 0
decode (suc (suc n)) with decode n
... | outerSlot i = outerSlot (suc i)
... | fieldKey label = fieldKey (suc label)

decode-encode : ∀ ref → decode (encode ref) ≡ ref
decode-encode (outerSlot zero) = refl
decode-encode (outerSlot (suc i)) rewrite decode-encode (outerSlot i) = refl
decode-encode (fieldKey zero) = refl
decode-encode (fieldKey (suc label)) rewrite decode-encode (fieldKey label) = refl

same-reference : ∀ x y → encode x ≡ encode y → x ≡ y
same-reference x y eq = sym (decode-encode x) ∙ (cong decode eq ∙ decode-encode y)

references : List Nat → Ren
references earlier i = encode (resolve earlier i)

matches : Field → List Field → Bool
matches f [] = false
matches f@(labelled label t) (labelled other u ∷ fields) with natEq label other
... | no _ = matches f fields
... | yes _ with termEq t u
...   | yes _ = true
...   | no _ = false

allMatch : List Field → List Field → Bool
allMatch [] ys = true
allMatch (x ∷ xs) ys with matches x ys
... | false = false
... | true = allMatch xs ys

Normalizer : Set → Set
Normalizer E = ∀ {Γ t} → Valid Γ → (a : Formed Γ t) → Work E (Answer Γ t (Formed.level a))

module Using {E : Set} (normalize : Normalizer E) where
  inspect : ∀ {P} → Requests.Plan P → Result E P
  inspect plan = decision (Requests.run (WithNormalForms.conversion normalize) plan)

  check : ∀ {Γ} → Valid Γ → List Nat → List Field → Result E (Telescope Γ)
  check g earlier [] = done end
  check g earlier (labelled label A ∷ fs) with contains label earlier
  ... | true = invalid
  ... | false = andThen (inspect (Rules.formationOf g (Rules.infer g A))) λ { (atLevel i p) →
    andThen (check (param✓ g p) (label ∷ earlier) fs) λ tail → done (bind label (atLevel i p) tail) }

  -- Renaming lifts under binders in the field type. The resulting
  -- comparison term is never an input to type checking.
  collect : ∀ {Γ} → Valid Γ → List Nat → Telescope Γ → Result E (List Field)
  collect g earlier end = done []
  collect g earlier (bind label a@(atLevel _ p) tail) =
    andThen (normalValue (normalize g a)) λ t →
    andThen (collect (param✓ g p) (label ∷ earlier) tail) λ fields →
    done (labelled label (ren (references earlier) t) ∷ fields)

  byKeys : ∀ {Γ} → Valid Γ → Telescope Γ → Telescope Γ → Bool → Bool → Result E Bool
  byKeys g left right true true =
    andThen (collect g [] left) λ as →
    andThen (collect g [] right) λ bs → done (allMatch as bs)
  byKeys _ _ _ _ _ = done false

  withComparison : ∀ {P} (Γ : Context) → List Field → List Field →
                   (Telescope Γ → Result E Bool → Result E P) → Result E P
  withComparison Γ xs ys use =
    andThen (inspect (Rules.validateContext Γ)) λ g →
    andThen (check g [] xs) λ left →
    andThen (check g [] ys) λ right →
    use left (byKeys g left right (included (keys xs) (keys ys)) (included (keys ys) (keys xs)))

  compareFields : Context → List Field → List Field → Result E Bool
  compareFields Γ xs ys = withComparison Γ xs ys (λ _ verdict → verdict)

compare : Nat → Context → List Field → List Field → Attempt Bool
compare k = Using.compareFields (WithBudget.service k)

module Cases where
  -- A : U 0, F : A -> U 0, constA : A -> U 0 := lambda x. A
  A = param nil (U 0)
  F = param A (Pi (var 0) (U 0))
  Γ = local F (Pi (var 1) (U 0)) (Lam (var 1) (U 0) (var 2))

  row : Nat → Nat → Term → List Field
  row first second family = labelled first (var 2) ∷ labelled second (App family (var 0)) ∷ []

  left = row 0 1 (var 1)
  right = row 1 0 (var 1)

  insufficient : compare 1 Γ left right ≡ pending
  insufficient = refl

  dependency-disappears : compare 2 Γ left right ≡ done true
  dependency-disappears = refl

  opaque-dependency : compare 2 Γ (row 0 1 (var 2)) (row 1 0 (var 2)) ≡ done false
  opaque-dependency = refl

  same-opaque : compare 2 Γ (row 0 1 (var 2)) (row 0 1 (var 2)) ≡ done true
  same-opaque = refl

  -- Two fields store types. A third has type (x : first) -> second.
  functions : Nat → Nat → Term → List Field
  functions a b result = labelled a (U 0) ∷ labelled b (U 0) ∷ labelled 2 result ∷ []
  original = functions 0 1 (Pi (var 1) (var 1))
  swapped = functions 1 0 (Pi (var 0) (var 2))
  wrong = functions 1 0 (Pi (var 1) (var 1))

  under-binder : compare 0 nil original swapped ≡ done true
  under-binder = refl

  same-slots-wrong-keys : compare 0 nil original wrong ≡ done false
  same-slots-wrong-keys = refl

  -- The same numeric slot can refer to an outer type or a record field.
  outer-field : compare 0 A (labelled 2 (var 0) ∷ labelled 0 (U 0) ∷ [])
                            (labelled 0 (U 0) ∷ labelled 2 (var 0) ∷ []) ≡ done false
  outer-field = refl

  duplicate : compare 2 Γ (row 0 0 (var 1)) left ≡ invalid
  duplicate = refl

  unbound : compare 0 nil (labelled 1 (var 0) ∷ labelled 0 (U 0) ∷ []) [] ≡ invalid
  unbound = refl

  shorter = labelled 0 (U 0) ∷ labelled 1 (U 0) ∷ []

  extra-key : compare 0 nil original shorter ≡ done false
  extra-key = refl

  missing-key : compare 0 nil shorter original ≡ done false
  missing-key = refl

  -- A key-set difference settles this comparison even when an equal-key
  -- comparison would exhaust its field normalization allowance.
  keys-before-normalizing : compare 1 Γ left (labelled 0 (var 2) ∷ []) ≡ done false
  keys-before-normalizing = refl
