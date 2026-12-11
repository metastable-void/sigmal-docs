{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module LexicalDefaults where

open import Agda.Builtin.Sigma using (Σ; _,_)
open import FunctionTerms
open import FunctionConversion using (U; Empty)
open import FunctionTyping
open import LocalDefinitions using (In; pastVar)
open import FunctionChecking using (Conversion; Judgment; yes; no; incomplete)
open import FunctionNormalization using (Work; complete; exhausted; module WithNormalForms; module WithBudget; absurd)

-- Each registration introduces a fresh binding. Its index and type here
-- have already been brought into the context at the hole.
data Entry (Γ : Context) : Set where
  entry : ∀ {A} (i : Nat) → Lookup Γ i A → Entry Γ

module Search {Γ : Context} {T : Term} (valid : Valid Γ) (target : Formed Γ T) where
  data Matches : List (Entry Γ) → List Nat → Set where
    end : Matches [] []
    miss : ∀ {i A es hits} {ref : Lookup Γ i A} →
           (In (env Γ) A T → Empty) → Matches es hits → Matches (entry i ref ∷ es) hits
    hit : ∀ {i A es hits} {ref : Lookup Γ i A} →
          In (env Γ) A T → Matches es hits → Matches (entry i ref ∷ es) (i ∷ hits)

  same-matches : ∀ {es a b} → Matches es a → Matches es b → a ≡ b
  same-matches end end = refl
  same-matches (miss _ xs) (miss _ ys) = same-matches xs ys
  same-matches (miss neq _) (hit eq _) = absurd (neq eq)
  same-matches (hit eq _) (miss neq _) = absurd (neq eq)
  same-matches (hit _ xs) (hit _ ys) = cong (_ ∷_) (same-matches xs ys)

  data Nearest : List (List (Entry Γ)) → List Nat → Set where
    none : Nearest [] []
    skip : ∀ {s scopes ids} → Matches s [] → Nearest scopes ids → Nearest (s ∷ scopes) ids
    found : ∀ {s scopes i ids} → Matches s (i ∷ ids) → Nearest (s ∷ scopes) (i ∷ ids)

  same-lookup : ∀ {scopes a b} → Nearest scopes a → Nearest scopes b → a ≡ b
  same-lookup none none = refl
  same-lookup (skip _ a) (skip _ b) = same-lookup a b
  same-lookup (skip a _) (found b) with same-matches a b
  ... | ()
  same-lookup (found a) (skip b _) with same-matches a b
  ... | ()
  same-lookup (found a) (found b) = same-matches a b

  first-typed : ∀ {es i ids} → Matches es (i ∷ ids) → Γ ⊢ var i ∶ T
  first-typed (miss _ rest) = first-typed rest
  first-typed (hit {ref = ref} eq _) = convert (variable′ ref) (Formed.formation target) eq

  selected : ∀ {scopes i} → Nearest scopes (i ∷ []) → Γ ⊢ var i ∶ T
  selected (skip _ rest) = selected rest
  selected (found proof) = first-typed proof

  specialize-selection : ∀ {Δ σ scopes i} → Assigns Γ Δ σ → Nearest scopes (i ∷ []) →
                Δ ⊢ σ i ∶ sub σ T
  specialize-selection substitution answer = substitute substitution (selected answer)

  module Using {E : Set} (service : Conversion E) where
    scan : (es : List (Entry Γ)) → Work E (Σ (List Nat) (Matches es))
    scan [] = complete ([] , end)
    scan (entry i ref ∷ es) with Conversion.compare service valid (lookupFormed valid ref) target
    ... | incomplete e = exhausted e
    ... | yes eq with scan es
    ...   | exhausted e = exhausted e
    ...   | complete (ids , proof) = complete (i ∷ ids , hit eq proof)
    scan (entry i ref ∷ es) | no neq with scan es
    ...   | exhausted e = exhausted e
    ...   | complete (ids , proof) = complete (ids , miss neq proof)

    lookup : (scopes : List (List (Entry Γ))) → Work E (Σ (List Nat) (Nearest scopes))
    lookup [] = complete ([] , none)
    lookup (s ∷ scopes) with scan s
    ... | exhausted e = exhausted e
    ... | complete (i ∷ ids , proof) = complete (i ∷ ids , found proof)
    ... | complete ([] , proof) with lookup scopes
    ...   | exhausted e = exhausted e
    ...   | complete (ids , rest) = complete (ids , skip proof rest)

-- [] means absent, a singleton selects a binding, and two or more indices
-- identify the competing registrations in the nearest matching scope.
data Outcome : Set where
  finished : List Nat → Outcome
  pending : Outcome

run : ∀ {Γ T} → Nat → (g : Valid Γ) → (t : Formed Γ T) → List (List (Entry Γ)) → Outcome
run budget g t scopes with Search.Using.lookup g t (WithNormalForms.conversion (WithBudget.service budget)) scopes
... | complete (ids , _) = finished ids
... | exhausted _ = pending

completed-lookup : ∀ {Γ T ids} budget (g : Valid Γ) (t : Formed Γ T) scopes →
                   run budget g t scopes ≡ finished ids → Search.Nearest g t scopes ids
completed-lookup budget g t scopes with Search.Using.lookup g t (WithNormalForms.conversion (WithBudget.service budget)) scopes
... | complete (_ , proof) = λ { refl → proof }
... | exhausted _ = λ ()

-- In the first context A and B are independent. In the second the same
-- positions are available, but B has the transparent definition A.
module Cases where
  AΓ = param nil (U 0)
  A-ok = param✓ nil✓ (universe′ 0)

  module Two (AB : Context) (okAB : Valid AB)
             (a : Lookup AB 1 (U 0)) (b : Lookup AB 0 (U 0)) where
    withX = param AB (var 1)
    Γ = param withX (var 1)
    okΓ = param✓ (param✓ okAB (variable′ a)) (variable′ (skipP b))

    atA : Formed Γ (var 3)
    atA = atLevel 0 (variable′ (skipP (skipP a)))
    atB : Formed Γ (var 2)
    atB = atLevel 0 (variable′ (skipP (skipP b)))

    x y : Entry Γ
    x = entry 1 (skipP hereP)
    y = entry 0 hereP

    both = (x ∷ y ∷ []) ∷ []

  module Generic = Two (param AΓ (U 0)) (param✓ A-ok (universe′ 0)) (skipP hereP) hereP
  module Refined = Two (local AΓ (U 0) (var 0)) (local✓ A-ok (universe′ 0) (variable′ hereP))
                       (skipD hereP) hereD

  earlier-x : run 0 Generic.okΓ Generic.atA Generic.both ≡ finished (1 ∷ [])
  earlier-x = refl

  earlier-y : run 0 Generic.okΓ Generic.atB Generic.both ≡ finished (0 ∷ [])
  earlier-y = refl

  -- A definite first match cannot win while the comparison with B is unfinished.
  unfinished-competitor : run 0 Refined.okΓ Refined.atA Refined.both ≡ pending
  unfinished-competitor = refl

  new-hole : run 1 Refined.okΓ Refined.atA Refined.both ≡ finished (1 ∷ 0 ∷ [])
  new-hole = refl

  shadow : run 1 Refined.okΓ Refined.atA ((Refined.y ∷ []) ∷ Refined.both) ≡ finished (0 ∷ [])
  shadow = refl

  -- A unique inner match settles the hole even when checking the outer
  -- scope at this budget would be inconclusive.
  skip-outer : run 0 Refined.okΓ Refined.atA ((Refined.x ∷ []) ∷ Refined.both) ≡ finished (1 ∷ [])
  skip-outer = refl

  outer-after-miss : run 0 Generic.okΓ Generic.atA ((Generic.y ∷ []) ∷ Generic.both) ≡ finished (1 ∷ [])
  outer-after-miss = refl

  inconclusive-inner : run 0 Refined.okΓ Refined.atA ((Refined.y ∷ []) ∷ Refined.both) ≡ pending
  inconclusive-inner = refl

  -- All four positions still identify the same binders after B becomes A.
  -- The original context contained no local defining equations.
  same-slots : Renames Generic.Γ Refined.Γ (λ i → i)
  Renames.position same-slots hereP = hereP
  Renames.position same-slots (skipP hereP) = skipP hereP
  Renames.position same-slots (skipP (skipP hereP)) = skipP (skipP hereD)
  Renames.position same-slots (skipP (skipP (skipP hereP))) = skipP (skipP (skipD hereP))
  Renames.body same-slots (pastVar (pastVar (pastVar (pastVar ()))))

  retained-x : Refined.Γ ⊢ var 1 ∶ var 3
  retained-x = renameTyped same-slots
    (Search.selected Generic.okΓ Generic.atA
     (completed-lookup 0 Generic.okΓ Generic.atA Generic.both earlier-x))

  unfinished-declaration : run 0 Refined.okΓ Refined.atB ((Refined.x ∷ []) ∷ []) ≡ pending
  unfinished-declaration = refl

  duplicate-declaration : run 1 Refined.okΓ Refined.atB ((Refined.x ∷ []) ∷ []) ≡ finished (1 ∷ [])
  duplicate-declaration = refl

-- The nearest outer default supplies the argument to the new initializer.
module InnerRegistration {Γ A i} (g : Valid Γ) (a : Formed Γ A)
  {scopes} (outer : Search.Nearest g a scopes (i ∷ []))
  (next : Term) (next-typed : Γ ⊢ next ∶ Pi A (ren suc A)) where
  open import LocalDefinitions using (raw; equality; dropRaised)
  open import FunctionConversion using (equal)

  old : Γ ⊢ var i ∶ A
  old = Search.selected g a outer

  value = App next (var i)
  checked : Γ ⊢ value ∶ A
  checked = convert (apply′ next-typed old) (Formed.formation a)
                    (raw (equality (dropRaised (var i) A)))

  inside = local Γ A value
  valid-inside = local✓ g (Formed.formation a) checked
  target : Formed inside (ren suc A)
  target = lookupFormed valid-inside hereD

  -- The initializer is checked before this singleton scope becomes visible.
  nearest : ∀ rest → Search.Nearest valid-inside target
    ((entry 0 hereD ∷ []) ∷ rest) (0 ∷ [])
  nearest rest = Search.found (Search.hit (raw equal) Search.end)

  later : inside ⊢ var 0 ∶ ren suc A
  later = Search.selected valid-inside target (nearest [])

  earlier : inside ⊢ var (suc i) ∶ ren suc A
  earlier = renameTyped weakenD old

  leave-later : Reduce (env Γ) (Let A value (var 0)) value
  leave-later = letR

  leave-earlier : Reduce (env Γ) (Let A value (var (suc i))) (var i)
  leave-earlier = letR

-- The source example elaborates its selected variables into this eliminator.
module Vectors where
  open import DependentReductions using (Vec; nil; cons)

  Row : Nat → Set
  Row n = Σ (Vec Nat n) (λ _ → Vec Nat n)

  elim : ∀ {n} (P : (j : Nat) → n ≡ j → Set) → P n refl →
         ∀ {m} (p : n ≡ m) → P m p
  elim P atRefl refl = atRefl

  choose : ∀ n m → Vec Nat n → Vec Nat m → n ≡ m → Row n
  choose n m xs ys p = elim (λ j _ → Vec Nat j → Row n) (λ v → xs , v) p ys

  first-vector second-vector : Vec Nat 1
  first-vector = cons 0 11 nil
  second-vector = cons 0 22 nil

  two-choices : choose 1 1 first-vector second-vector refl ≡ (first-vector , second-vector)
  two-choices = refl

-- Reuse the selected reference in the ordinary handle-transfer checker.
module Owned where
  import HandleTransfer as H
  open import FunctionChecking using (module Check)
  open import FunctionNormalization using (accepted; outcome)

  module C = Check (WithNormalForms.conversion (WithBudget.service 2))

  evidence : ∀ {E P} (j : Judgment E P) → outcome j ≡ accepted → P
  evidence (yes p) refl = p
  evidence (no _) ()
  evidence (incomplete _) ()

  indexOf : ∀ {Γ i T} → Γ ⊢ var i ∶ T → Nat
  indexOf {i = i} _ = i

  -- h is the argument. The fresh default now holds the result of pass h.
  registered = local H.context (var 3) H.once
  valid₁ = evidence (C.validateContext registered) refl
  type₁ : Formed registered (var 4)
  type₁ = lookupFormed valid₁ hereD

  first : registered ⊢ var 0 ∶ var 4
  first = Search.selected valid₁ type₁
    (completed-lookup 2 valid₁ type₁ ((entry 0 hereD ∷ []) ∷ []) refl)

  -- moved = pass _;  'moved' is an ordinary binding, not a registration.
  move = App (var 2) (var (indexOf first))
  afterMove = local registered (var 4) move
  valid₂ = evidence (C.validateContext afterMove) refl
  type₂ : Formed afterMove (var 5)
  type₂ = lookupFormed valid₂ (skipD hereD)

  again : afterMove ⊢ var 1 ∶ var 5
  again = Search.selected valid₂ type₂
    (completed-lookup 2 valid₂ type₂ ((entry 1 (skipD hereD) ∷ []) ∷ []) refl)

  -- Read one binding, then return the current owner.
  readAndReturn : Nat → Term
  readAndReturn i = Let (var 3) H.once
    (Let (var 4) move (Let (var 6) (App (var 4) (var i)) (var 1)))

  borrowDefault : H.check (H.readAfterMove (indexOf first)) ≡ H.checked H.transferred
  borrowDefault = refl

  reuseAfterMove : H.check (readAndReturn (indexOf again)) ≡ H.checked H.unavailable
  reuseAfterMove = refl

  useCurrentOwner : H.check (readAndReturn 0) ≡ H.checked H.transferred
  useCurrentOwner = refl
