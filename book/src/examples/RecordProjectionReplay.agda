{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordProjectionReplay where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import FunctionTerms
open import FunctionTyping using (Context; param)
open import FunctionNormalization using (module WithBudget)
open import FunctionBinders using (Header; result; bind; signature; abstraction)
open import ConstructorScope using (smaller)
open import RecordFieldComparison using (Field; labelled; Attempt; done; invalid; pending;
                                         andThen; decision; compare; module Using)
open import RecordLiteralChecking using (module Variable; project; Projection)
open Variable using (select; Access)
open import NominalWrapperReplay using (acceptsType; _and_)

-- Only field types see earlier fields. Keep their binders when substituting.
instantiate : Sub → List Field → List Field
instantiate σ [] = []
instantiate σ (labelled k A ∷ rest) =
  labelled k (sub σ A) ∷ instantiate (liftS inner σ) rest

-- Unfold only the declared row, in its own order. The result initially sees
-- the first argument. Each field introduces one more binder.
curry : List Field → Term → Header
curry [] B = result B
curry (labelled _ A ∷ rest) B = bind A (curry rest (ren suc B))

typed : Nat → Context → Term → Term → Attempt Bool
typed fuel Γ A v = andThen (decision (WithBudget.replay fuel Γ A v)) λ _ → done true

-- Input carries the declared function type, both lambda annotations and the key.
data Selector : Set where
  selects : Term → List Field → Term → Term → List Field → Nat → Selector

producer : Nat → Context → Selector → Attempt Bool
producer fuel Γ (selects A fields B T row key) with smaller 0 B
... | nothing = pending
... | just C =
  Using.withComparison (WithBudget.service fuel) (param Γ A) fields row λ declared verdict →
  verdict and (andThen (select key declared) λ p →
    typed fuel Γ (signature (bind A rest)) (abstraction (bind T rest) (var (Access.index p))))
  where rest = curry fields C

-- Both the consumer's literal annotation and the function type must agree.
call : Nat → Context → Selector → Term → List Field → List Field → Term → Attempt Bool
call fuel Γ d@(selects A fields B _ _ key) n row xs claim with smaller 0 B
... | nothing = pending
... | just C =
  producer fuel Γ d and
  typed fuel Γ A n and
  compare fuel Γ (instantiate (single n) fields) row and
  (andThen (project fuel Γ row xs key) λ p →
    typed fuel Γ (C [ n ]) (Projection.value p) and
    acceptsType fuel Γ (C [ n ]) claim)

module Example where
  open import ClosedIdentityReplay using (atEndpoints; module UnitReplay)
  open UnitReplay using (families; exported)

  -- Refl, Same, Next, Zero, Unary.
  N = var 4
  z = var 3
  one = App (var 2) z
  P = atEndpoints (var 1) N z
  witness = App (App (var 0) N) z
  premise = atEndpoints (var 2) (var 5) (var 4) (var 0)
  row : Nat → Term → List Field
  row k t = labelled k t ∷ []
  facts = row 0 premise
  fromFacts = selects N facts (ren suc premise) N facts 0

  valid : producer 2 families fromFacts ≡ done true
  valid = refl

  missing-key : producer 2 families (selects N facts (ren suc premise) N facts 1) ≡ invalid
  missing-key = refl

  atZero : call 2 families fromFacts z (row 0 exported) (row 0 witness) exported ≡ done true
  atZero = refl

  atOne : call 2 families fromFacts one (row 0 (P one)) (row 0 witness) (P one) ≡ invalid
  atOne = refl

  false-annotation : call 2 families fromFacts one (row 0 exported) (row 0 witness) exported ≡ done false
  false-annotation = refl

  -- The second field uses the first, which the projection returns.
  fields = labelled 0 (var 5) ∷ labelled 1 (atEndpoints (var 3) (var 6) (var 5) (var 0)) ∷ []
  first = selects N fields (var 6) N fields 0
  actual = labelled 0 N ∷ labelled 1 premise ∷ []
  entries : Term → List Field
  entries t = labelled 1 witness ∷ labelled 0 t ∷ []

  reordered : call 2 families first z actual (entries z) N ≡ done true
  reordered = refl

  ignored-field : call 2 families first z actual (entries one) N ≡ invalid
  ignored-field = refl

  -- The proof refers to the stored field a. The requested result mentions n.
  wrong-endpoint : producer 2 families (selects N fields (ren suc premise) N fields 1) ≡ invalid
  wrong-endpoint = refl

  -- Match the annotation by key, then find the slot in the declared order.
  extra = labelled 1 (var 5) ∷ labelled 0 (ren suc premise) ∷ []
  permuted = labelled 0 premise ∷ labelled 1 (var 6) ∷ []
  exchange : producer 2 families (selects N extra (ren suc premise) N permuted 0) ≡ done true
  exchange = refl

  wrong-argument : producer 2 families (selects N facts (ren suc premise) exported facts 0) ≡ invalid
  wrong-argument = refl

  outside-fragment : producer 2 families (selects N facts (var 0) N facts 0) ≡ pending
  outside-fragment = refl

  module Positions where
    open import FunctionConversion using (U)

    -- Shape : U 0, P : Shape → U 0. Supply P first in the literal.
    schema = labelled 0 (U 0) ∷ labelled 1 (Pi (var 0) (U 0)) ∷ []
    table : Term → List Field
    table body = labelled 1 (Lam N (U 0) body) ∷ labelled 0 N ∷ []

    -- x : table.P s, and choose has domain D.
    arguments : Nat → Term → Term → Term → Term → Attempt Bool
    arguments fuel body s x D = andThen (project fuel families schema (table body) 1) λ p →
      let A = App (Projection.value p) s in
      typed fuel families A x and acceptsType fuel families A D

    alwaysN = ren suc N
    numeral : Nat → Term
    numeral zero = z
    numeral (suc n) = App (var 2) (numeral n)

    selected : arguments 1 alwaysN z (numeral 7) N ≡ done true
    selected = refl

    needs-beta : arguments 0 alwaysN z (numeral 7) N ≡ pending
    needs-beta = refl

    discarded-argument : arguments 1 alwaysN witness (numeral 7) N ≡ invalid
    discarded-argument = refl

    wrong-domain : arguments 1 alwaysN z (numeral 7) (P z) ≡ done false
    wrong-domain = refl

    -- P s = Same Unary Zero s. Refl at zero fails at the successor.
    at-zero : arguments 1 premise z witness (P z) ≡ done true
    at-zero = refl

    at-one : arguments 1 premise one witness (P one) ≡ invalid
    at-one = refl

module OpenPositions where
  open import FunctionConversion using (U)
  open import FunctionTyping using (nil; nil✓)
  open import Agda.Builtin.Sigma using (Σ; _,_; fst)
  open import RecordFieldComparison using (Telescope)
  open Variable using (opened; valid; past; raise)
  open Example.Positions using (schema)

  -- For d : { A : U 0, default : A }, check d.default against d.A.
  defaults : List Field → List Field
  defaults tail = labelled 0 (U 0) ∷ labelled 1 (var 0) ∷ tail
  readDefault : List Field → Attempt Bool
  readDefault fields =
    andThen (Using.check (WithBudget.service 0) nil✓ [] fields) λ t →
    andThen (select 0 t) λ a →
    andThen (select 1 t) λ x →
    typed 0 (opened t) (var (Access.index a)) (var (Access.index x))

  dependent : readDefault (defaults []) ≡ done true
  dependent = refl

  duplicate : readDefault (defaults (labelled 0 (U 0) ∷ [])) ≡ invalid
  duplicate = refl

  unused : readDefault (defaults (labelled 2 (var 2) ∷ [])) ≡ invalid
  unused = refl

  checkedTable : Σ (Telescope nil) λ t →
                 Using.check (WithBudget.service 0) nil✓ [] schema ≡ done t
  checkedTable = _ , refl
  row = fst checkedTable
  table = opened row

  table-context : table ≡ param (param nil (U 0)) (Pi (var 0) (U 0))
  table-context = refl

  -- The same key on a second receiver names a different variable.
  second : Nat → (Telescope table → Ren) → Attempt Bool
  second k shift =
    andThen (Using.check (WithBudget.service 0) (valid row nil✓) [] schema) λ other →
    andThen (select 1 row) λ f →
    andThen (select k other) λ g →
    let Δ = opened other
        A = raise other (Access.type f)
    in typed 0 Δ A (var (shift other (Access.index f))) and
       typed 0 Δ (Access.type g) (var (Access.index g)) and
       acceptsType 0 Δ A (Access.type g)

  separate : second 1 past ≡ done false
  separate = refl

  unshifted : second 1 (λ _ i → i) ≡ invalid
  unshifted = refl

  absent : second 2 past ≡ invalid
  absent = refl

  -- Assume T = Tree 0 r, M : T → U 0, rec : (t : T) → M t.
  motives = param (param table (U 0)) (Pi (var 0) (U 0))
  calls = param motives (Pi (var 1) (App (var 1) (var 0)))

  -- Extend by s : Shape, x : P s, choose : P s → T.
  positions = param (param calls (var 4)) (App (var 4) (var 0))
  Γ = param positions (Pi (App (var 5) (var 1)) (var 5))
  -- From nearest to farthest the binders are choose, x, s, rec, M, T, P, Shape.
  domain = App (var 6) (var 2)

  selected : typed 0 Γ (var 5) (App (var 0) (var 1)) ≡ done true
  selected = refl

  position-as-shape : typed 0 Γ (U 0) (App (var 6) (var 1)) ≡ invalid
  position-as-shape = refl

  -- Add s′ and x′ : P s′. The domain of choose remains P s.
  other = param (param Γ (var 7)) (App (var 7) (var 0))
  original-shape : typed 0 other (var 7) (App (var 2) (var 3)) ≡ done true
  original-shape = refl

  other-shape : typed 0 other (var 7) (App (var 2) (var 0)) ≡ invalid
  other-shape = refl

  -- Under y : P s, index 0 denotes y and 2 denotes x.
  child : Nat → Term
  child i = App (var 1) (var i)
  atChild : Nat → Term
  atChild i = App (var 5) (child i)
  -- Check λ y → rec (choose j) against (y : P s) → M (choose i).
  check : Nat → Nat → Attempt Bool
  check i j = typed 0 Γ (Pi domain (atChild i))
                (Lam domain (atChild i) (App (var 4) (child j)))

  each-child : check 0 0 ≡ done true
  each-child = refl

  only-x : check 2 2 ≡ done true
  only-x = refl

  wrong-child : check 0 2 ≡ invalid
  wrong-child = refl

  module Generated where
    open import FunctionTyping using (Valid; _⊢_∶_; typeFormed; Formed; convert; local)
    open import FunctionChecking using (yes; no; module ReplayEvidence)
    open ReplayEvidence using (checked)
    open import FunctionNormalization using (answer; complete; exhausted)
    import IndexedChildren as H
    import FamilyConstructors as C
    open import FunctionNormalization using (natEq)
    open import Agda.Builtin.Nat using (_+_)
    open import ConstructorExport using (arity)

    -- The fixture takes a parameter context. No local can stand for the family.
    parameters : Context → Bool
    parameters nil = true
    parameters (param Δ _) = parameters Δ
    parameters (local _ _ _) = false

    -- A method type needs only the motive. Supply the recursor at computation time.
    record Hypothesis (Δ : Context) (R : Term) : Set where
      constructor hypothesis
      field
        type : Term
        formed : Formed Δ type
        supply : ∀ {rec} → Δ ⊢ rec ∶ R → Σ Term (λ t → Δ ⊢ t ∶ type)

    build : ∀ {Δ M f F j} → Nat → ∀ p l ix → Valid Δ → Δ ⊢ H.family p l ∶ signature ix →
            Δ ⊢ M ∶ H.motiveTy ix (H.family p l) j → Δ ⊢ f ∶ F →
            Attempt (Maybe (Hypothesis Δ (H.recTy ix (H.family p l) M)))
    build {M = M} {f} {j = j} k p l ix g t m v with WithBudget.service k g (typeFormed g v)
    ... | exhausted _ = pending
    ... | complete (answer F sort _ eq) with C.classify (l + p) (p + arity ix) F
    ...   | no _ = invalid
    ...   | yes (C.ordinary _) = done nothing
    ...   | yes (C.recursive {h = h} c) with natEq (C.prefix p l c) p
    ...     | no _ = invalid
    ...     | yes same =
      let xs = H.indices p c
          module G = H.Generate h ix xs g (convert v sort eq) t
                       (sym (H.length-indices p (arity ix) c)) (H.endpoint p (arity ix) l c same)
      in done (just (hypothesis (H.hypType h xs M f) (G.formed {j = j} m)
                       λ {rec} r → H.hypTerm h xs M rec f , G.correct {M = M} r))

    -- The field is newest. The motive precedes it and follows the parameters.
    plan : Nat → ∀ Δ m p ix → Attempt (Maybe (Hypothesis Δ (H.recTy ix (H.family p (suc m)) (var m))))
    plan k Δ zero p ix = invalid
    plan k Δ m@(suc _) p ix with parameters Δ
    ... | false = invalid
    ... | true =
      let T = H.family p (suc m)
      in andThen (decision (WithBudget.replay k Δ (signature ix) T)) λ { (checked g _ t) →
         andThen (decision (WithBudget.replay k Δ (H.motiveTy ix T 0) (var m))) λ { (checked _ _ motive) →
         andThen (decision (WithBudget.infer k g (var 0))) λ { (_ , v) →
         build {j = 0} k p (suc m) ix g t motive v } } }

    -- In the computation test the recursor immediately follows the motive.
    checkIndexed : Nat → Context → Nat → Nat → Header → Term → Attempt (Maybe Bool)
    checkIndexed k Δ zero p ix wanted = invalid
    checkIndexed k Δ i@(suc _) p ix wanted =
      andThen (decision (WithBudget.replay k Δ R (var i))) λ { (checked _ _ r) →
      andThen (plan k Δ (suc i) p ix) (verify r) }
      where
        R = H.recTy ix (H.family p (suc (suc i))) (var (suc i))
        verify : Δ ⊢ var i ∶ R → Maybe (Hypothesis Δ R) → Attempt (Maybe Bool)
        verify _ nothing = done nothing
        verify r (just h) =
          let t = fst (Hypothesis.supply h r)
          in andThen (acceptsType k Δ (Hypothesis.type h) wanted and typed k Δ wanted t)
               λ b → done (just b)

    checkField : Nat → Context → Nat → Term → Attempt (Maybe Bool)
    checkField k Δ i = checkIndexed k Δ i 0 (result (U 0))

    directGoal = App (var 2) (var 0)
    straight : checkField 0 (param calls (var 2)) 1 directGoal ≡ done (just true)
    straight = refl

    selected-position : checkField 0 Γ 3 (Pi domain (atChild 0)) ≡ done (just true)
    selected-position = refl

    -- (s : Shape) → P s → T
    pair = param calls (Pi (var 4) (Pi (App (var 4) (var 0)) (var 4)))
    applied : Nat → Nat → Term
    applied x y = App (App (var 2) (var x)) (var y)
    goal : Term → Term
    goal t = App (var 4) t
    pairGoal = Pi (var 5) (Pi (App (var 5) (var 0)) (goal (applied 1 0)))

    dependent-arguments : checkField 0 pair 1 pairGoal ≡ done (just true)
    dependent-arguments = refl

    -- With two arguments of the same type, both orders select a tree.
    square = param calls (Pi (var 4) (Pi (var 5) (var 4)))
    squareGoal : Term → Term
    squareGoal t = Pi (var 5) (Pi (var 6) (goal t))

    in-order : checkField 0 square 1 (squareGoal (applied 1 0)) ≡ done (just true)
    in-order = refl

    swapped = applied 0 1
    reversedCall = Lam (var 5) (Pi (var 6) (goal swapped))
                    (Lam (var 6) (goal swapped) (App (var 3) swapped))

    reversed : typed 0 square (squareGoal swapped) reversedCall ≡ done true
    reversed = refl

    wrong-order : typed 0 square (squareGoal (applied 1 0)) reversedCall ≡ invalid
    wrong-order = refl

    -- Expose the field type before deciding whether it contains a child.
    appliedType : Nat → Term → Attempt (Maybe Bool)
    appliedType k body = checkField k (param calls (App (Lam (U 0) (U 0) body) (var 2))) 1 directGoal

    unfinished : appliedType 0 (var 0) ≡ pending
    unfinished = refl

    exposed : appliedType 1 (var 0) ≡ done (just true)
    exposed = refl

    discarded : appliedType 1 (var 5) ≡ done nothing
    discarded = refl

    independent : checkField 0 (param calls (Pi (var 4) (App (var 4) (var 0)))) 1 directGoal
                  ≡ done nothing
    independent = refl

    negative : appliedType 1 (Pi (var 0) (var 1)) ≡ invalid
    negative = refl

    -- (T → Shape) → T and G T are both well-formed field types.
    double = Pi (Pi (var 2) (var 5)) (var 3)
    family = param calls (Pi (U 0) (U 0))
    nested = App (var 0) (var 3)
    formed : (typed 0 calls (U 0) double and typed 0 family (U 0) nested) ≡ done true
    formed = refl

    double-negative : checkField 0 (param calls double) 1 directGoal ≡ invalid
    double-negative = refl

    nested-family : checkField 0 (param family nested) 2 (App (var 3) (var 0)) ≡ invalid
    nested-family = refl

    distinct-slots : checkField 0 (param calls (var 2)) 0 directGoal ≡ invalid
    distinct-slots = refl

    module TwoParameters where
      -- D : (A B : U 0) → A → U 0. No recursor is present.
      d = Pi (U 0) (Pi (U 0) (Pi (var 1) (U 0)))
      base = param (param (param nil d) (U 0)) (U 0)
      ix : Nat → Header
      ix a = bind (var a) (result (U 0))
      withM = param base (H.motiveTy (ix 1) (H.family 2 0) 0)
      callback : Nat → Nat → Term
      callback a b = Pi (var a) (App (App (App (var 4) (var (suc a))) (var (suc b))) (var 0))
      expected = Pi (var 3) (App (App (var 2) (var 0)) (child 0))
      method : Nat → Nat → Attempt Bool
      method a b =
        let Δ = param withM (callback a b)
        in andThen (plan 0 Δ 1 2 (ix 3)) λ where
          nothing → invalid
          (just h) → acceptsType 0 Δ (Hypothesis.type h) expected

      ordered : method 2 1 ≡ done true
      ordered = refl
      swapped-forms : typed 0 withM (U 0) (callback 1 2) ≡ done true
      swapped-forms = refl
      swapped-parameters : method 1 2 ≡ invalid
      swapped-parameters = refl

    module Tagged where
      open C.RecordedParameters using (tagScope; at; stepField)
      index : Nat → Header
      index n = bind (var n) (result (U 0))

      -- D tag : N → U 0. The parent is at z, the callback returns a child at k.
      withM = param tagScope (H.motiveTy (index 3) (H.family 1 0) 0)
      withRec = param withM (H.recTy (index 4) (H.family 1 1) (var 0))
      callback : Nat → Attempt (Maybe Bool)
      callback p = checkIndexed 0 (param withRec (ren suc (ren suc (stepField p)))) 1 1 (index 6)
                     (Pi (var 6) (App (App (var 3) (var 0)) (child 0)))

      at-k : callback 1 ≡ done (just true)
      at-k = refl

      changed-tag : callback 0 ≡ invalid
      changed-tag = refl

      -- When inferring the split, D k k prevents even tag from being uniform.
      changing : C.Occurrences.fieldPrefix 2 2 0 (ren suc (stepField 0)) ≡ just 0
      changing = refl

      missing-index : C.Occurrences.fieldPrefix 2 1 0 (App (var 1) (var 0)) ≡ nothing
      missing-index = refl

      -- Even an index of the right type cannot mention D.
      withPack = param withRec (Pi (Pi (var 5) (Pi (var 6) (U 0))) (var 6))
      hidden = App (App (var 4) (var 3)) (App (var 0) (var 4))
      well-typed : typed 0 withPack (U 0) hidden ≡ done true
      well-typed = refl
      hiddenGoal = App (App (var 3) (App (var 1) (var 5))) (var 0)
      self-in-index : checkIndexed 0 (param withPack hidden) 2 1 (index 7) hiddenGoal ≡ invalid
      self-in-index = refl

      -- An earlier constructor field k supplies the index of a direct child.
      direct = param (param withRec (var 5)) (at 4 3 0)
      at-earlier-field : checkIndexed 0 direct 2 1 (index 7) (App (App (var 3) (var 1)) (var 0))
                         ≡ done (just true)
      at-earlier-field = refl

    module Dependent where
      -- D : (s : Shape) → P s → U 0. Both indices are bound by the callback.
      ix : Nat → Header
      ix n = bind (var n) (bind (App (var n) (var 0)) (result (U 0)))
      withD = param table (signature (ix 1))
      withM = param withD (H.motiveTy (ix 2) (var 0) 0)
      withRec = param withM (H.recTy (ix 3) (var 1) (var 0))
      fieldType = Pi (var 4) (Pi (App (var 4) (var 0)) (C.RecordedParameters.at 4 1 0))
      expected = Pi (var 5) (Pi (App (var 5) (var 0))
                   (App (C.RecordedParameters.at 4 1 0) (applied 1 0)))
      two-indices : checkIndexed 0 (param withRec fieldType) 1 0 (ix 5) expected ≡ done (just true)
      two-indices = refl

    module Substitution where
      open FunctionBinders using (subHeader)
      -- Replacing T by D tag keeps only k in the index list of T k.
      callback = bind (var 3) (result (App (var 1) (var 0)))
      replaceT = single (App (var 1) (var 0))
      still-one : H.at (subHeader replaceT callback) (var 0 ∷ []) (App (var 1) (var 0))
                  ≡ C.RecordedParameters.at 2 1 0
      still-one = H.sub-child replaceT callback (var 0 ∷ []) (var 0) refl
