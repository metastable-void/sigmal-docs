{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module FunctionSelectors where

open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import FunctionTerms
open import FunctionConversion using (U; One; Empty; equal; inside; here; contractApp; contractLet)
open import LocalDefinitions using (In; raw; reverse; trans; expand; substIn; dropRaised)
open import FunctionTyping
open import FunctionNormalization using (Finished; finished; sortShape; piShape; absurd;
                                         Terminates; normalize; sameNormal) renaming (answer to normalAt)
open import TranslatedTyping using (TargetNormalization; sourceNormalization)
open import WellFounded using (_<_; z≤; s≤)

-- X : U level, followed by n values of type X. Binder zero is the most recent.
arguments : Nat → Nat → Context
arguments level zero = param nil (U level)
arguments level (suc n) = param (arguments level n) (var n)

carrier : ∀ level n → Lookup (arguments level n) n (U level)
carrier level zero = hereP
carrier level (suc n) = skipP (carrier level n)

valid : ∀ level n → Valid (arguments level n)
valid level zero = param✓ nil✓ (universe′ level)
valid level (suc n) = param✓ (valid level n) (variable′ (carrier level n))

data Entry (level n : Nat) : Nat → Term → Set where
  typeName : Entry level n n (U level)
  valueName : ∀ {i} → i < n → Entry level n i (var n)

entry : ∀ level n {i A} → Lookup (arguments level n) i A → Entry level n i A
entry level zero hereP = typeName
entry level zero (skipP ())
entry level (suc n) hereP = valueName (s≤ z≤)
entry level (suc n) (skipP p) with entry level n p
... | typeName = typeName
... | valueName bound = valueName (s≤ bound)

stays : ∀ level n i → expand (env (arguments level n)) i ≡ var i
stays level zero zero = refl
stays level zero (suc i) = refl
stays level (suc n) zero = refl
stays level (suc n) (suc i) = cong (ren suc) (stays level n i)

-- Only beta and let at the head can hide an argument in this context.
data HeadStep : Term → Term → Set where
  beta : ∀ {A B t a} → HeadStep (App (Lam A B t) a) (t [ a ])
  zeta : ∀ {A v t} → HeadStep (Let A v t) (t [ v ])
  operator : ∀ {f g a} → HeadStep f g → HeadStep (App f a) (App g a)

ordinary : ∀ {t u} → HeadStep t u → One t u
ordinary beta = contractApp
ordinary zeta = contractLet
ordinary (operator step) = inside (here (ordinary step))

Weak : Term → Set
Weak t = ∀ {u} → HeadStep t u → Empty

module At (level n : Nat) where
  Γ = arguments level n

  rigid : ∀ i → Finished (env Γ) (var i)
  rigid i = finished (λ ()) (stays level n i)

  data Shape : Term → Term → Set where
    typeTerm : ∀ {t T} j → In (env Γ) T (U j) → Shape t T
    functionTerm : ∀ {A B b T} → In (env Γ) T (Pi A B) → Shape (Lam A B b) T
    argumentTerm : ∀ {i T} → i < n → In (env Γ) T (var n) → Shape (var i) T

  retag : ∀ {t T V} → In (env Γ) T V → Shape t T → Shape t V
  retag e (typeTerm j t) = typeTerm j (trans (reverse e) t)
  retag e (functionTerm f) = functionTerm (trans (reverse e) f)
  retag e (argumentTerm i v) = argumentTerm i (trans (reverse e) v)

  sortIsNotPi : ∀ {j A B} → In (env Γ) (Pi A B) (U j) → Empty
  sortIsNotPi {j} eq with piShape {t = U j} (finished (λ { (inside ()) }) refl) (reverse eq)
  ... | ()

  X-is-not-Pi : ∀ {A B} → In (env Γ) (var n) (Pi A B) → Empty
  X-is-not-Pi eq with piShape (rigid n) eq
  ... | ()

  -- A stuck application would need a function in the context.
  classify : ∀ {t T} → Weak t → Γ ⊢ t ∶ T → Shape t T
  classify nf (variable′ p) with entry level n p
  ... | typeName = typeTerm level (raw equal)
  ... | valueName i = argumentTerm i (raw equal)
  classify nf (universe′ j) = typeTerm (suc j) (raw equal)
  classify nf (product {i = i} {j} _ _) = typeTerm (maxN i j) (raw equal)
  classify nf (lambda _ _ _) = functionTerm (raw equal)
  classify nf (apply′ f _) with classify (λ step → nf (operator step)) f
  ... | typeTerm j eq = absurd (sortIsNotPi eq)
  ... | argumentTerm i eq = absurd (X-is-not-Pi (reverse eq))
  ... | functionTerm _ = absurd (nf beta)
  classify nf (let′ _ _ _) = absurd (nf zeta)
  classify nf (convert p _ eq) = retag eq (classify nf p)

  record Selection (t : Term) : Set where
    constructor selects
    pattern
    field
      position : Nat
      inRange : position < n
      atPosition : In (env Γ) t (var position)

  open Selection

  samePosition : ∀ {t} (a b : Selection t) → position a ≡ position b
  samePosition (selects i _ a) (selects j _ b) with sameNormal (rigid i) (rigid j) (trans (reverse a) b)
  ... | refl = refl

  observe : ∀ {t v} → Weak v → Γ ⊢ v ∶ var n → In (env Γ) t v →
            Σ (Selection t) (λ s → v ≡ var (position s))
  observe nf p e with classify nf p
  ... | argumentTerm {i} bound _ = selects i bound e , refl
  ... | functionTerm eq = absurd (X-is-not-Pi eq)
  ... | typeTerm j eq with sortShape (rigid n) eq
  ...   | ()

  selection : ∀ {t} → Γ ⊢ t ∶ var n → Terminates (env Γ) t → Selection t
  selection p sn with normalize (valid level n) p sn
  ... | normalAt _ q nf eq = fst (observe (λ s → Finished.normal nf (ordinary s)) q eq)

-- A closed function can be used under any fresh binders.
intoContext : ∀ {Δ ρ} → Renames nil Δ ρ
intoContext = renames (λ ()) (λ ())

unaryType : Nat → Term
unaryType level = Pi (U level) (Pi (var 0) (var 1))

binaryType : Nat → Term
binaryType level = Pi (U level) (Pi (var 0) (Pi (var 1) (var 2)))

callOne callTwo : Term → Term
callOne f = App (App (ren (λ i → suc (suc i)) f) (var 1)) (var 0)
callTwo f = App (App (App (ren (λ i → suc (suc (suc i))) f) (var 2)) (var 1)) (var 0)

unary : ∀ level {f} → TargetNormalization → nil ⊢ f ∶ unaryType level →
        In (env (arguments level 1)) (callOne f) (var 0)
unary level {f} target proof with At.selection level 1 call (sourceNormalization target (valid level 1) call)
  where
    call : arguments level 1 ⊢ callOne f ∶ var 1
    call = apply′ (apply′ (renameTyped intoContext proof) (variable′ (skipP hereP))) (variable′ hereP)
... | At.selects zero _ eq = eq
... | At.selects (suc i) (s≤ ()) eq

binary : ∀ level {f} → TargetNormalization → nil ⊢ f ∶ binaryType level →
         At.Selection level 2 (callTwo f)
binary level {f} target proof = At.selection level 2 call (sourceNormalization target (valid level 2) call)
  where
    call : arguments level 2 ⊢ callTwo f ∶ var 2
    call = apply′ (apply′ (apply′ (renameTyped intoContext proof) (variable′ (skipP (skipP hereP))))
                   (variable′ (skipP hereP))) (variable′ hereP)

emptyAssignment : ∀ {Δ} → Assigns nil Δ var
emptyAssignment = assigns (λ ()) (λ ())

-- Substitution of the caller’s arguments cancels the weakening of the closed function.
restoreHead : ∀ σ ρ → (∀ i → σ (ρ i) ≡ var i) → ∀ f → sub σ (ren ρ f) ≡ f
restoreHead σ ρ same f = subRen σ ρ var same f ∙ subId var (λ _ → refl) f

unaryAt : ∀ {level f Δ A x} → TargetNormalization → nil ⊢ f ∶ unaryType level →
          Δ ⊢ A ∶ U level → Δ ⊢ x ∶ A → In (env Δ) (App (App f A) x) x
unaryAt {level} {f} {Δ} {A} {x} target proof a v = instantiate
  (substIn σ (Assigns.equations args) (unary level target proof))
  where
    σ = consSub x (consSub A var)

    args : Assigns (arguments level 1) Δ σ
    args = assignParam (assignParam emptyAssignment a) v

    instantiate : In (env Δ) (sub σ (callOne f)) x → In (env Δ) (App (App f A) x) x
    instantiate p rewrite restoreHead σ (λ i → suc (suc i)) (λ _ → refl) f = p

data Side : Set where first second : Side

picked : Side → Term → Term → Term
picked first x y = x
picked second x y = y

record Uniform (level : Nat) (f : Term) : Set where
  constructor chooses
  field
    side : Side
    atCall : ∀ {Δ A x y} → Δ ⊢ A ∶ U level → Δ ⊢ x ∶ A → Δ ⊢ y ∶ A →
             In (env Δ) (App (App (App f A) x) y) (picked side x y)

uniform : ∀ level {f} → TargetNormalization → nil ⊢ f ∶ binaryType level → Uniform level f
uniform level {f} target proof = pick (binary level target proof)
  where
    applyAt : ∀ {i Δ A x y} → In (env (arguments level 2)) (callTwo f) (var i) →
              Δ ⊢ A ∶ U level → Δ ⊢ x ∶ A → Δ ⊢ y ∶ A →
              In (env Δ) (App (App (App f A) x) y) (consSub y (consSub x (consSub A var)) i)
    applyAt {i} {Δ} {A} {x} {y} eq a u v = instantiate (substIn σ (Assigns.equations args) eq)
      where
        σ = consSub y (consSub x (consSub A var))

        args : Assigns (arguments level 2) Δ σ
        args = assignParam (assignParam (assignParam emptyAssignment a) u) v

        instantiate : In (env Δ) (sub σ (callTwo f)) (σ i) →
                      In (env Δ) (App (App (App f A) x) y) (σ i)
        instantiate p rewrite restoreHead σ (λ j → suc (suc (suc j))) (λ _ → refl) f = p

    pick : At.Selection level 2 (callTwo f) → Uniform level f
    pick (At.selects zero _ eq) = chooses second (applyAt {zero} eq)
    pick (At.selects (suc zero) _ eq) = chooses first (applyAt {1} eq)
    pick (At.selects (suc (suc i)) (s≤ (s≤ ())) eq)

-- Specializations of the imported identity at a finite level and its successor.
module TwoLevels {u : Nat} {Γ : Context} {A x f g : Term}
                 (a : Γ ⊢ A ∶ U u) (v : Γ ⊢ x ∶ A)
                 (small : Γ ⊢ f ∶ unaryType u) (large : Γ ⊢ g ∶ unaryType (suc u)) where
  number = App (App f A) x
  selected = App (App g (U u)) A
  again = App f selected

  -- The codomain of the inner arrow is the weakened carrier.
  call : ∀ {B y h i} → Γ ⊢ h ∶ unaryType i → Γ ⊢ B ∶ U i → Γ ⊢ y ∶ B →
         Γ ⊢ App (App h B) y ∶ B
  call {B} {y} fn b w with apply′ (apply′ fn b) w
  ... | p rewrite dropRaised y B = p

  typed-number : Γ ⊢ number ∶ A
  typed-number = call small a v

  typed-selected : Γ ⊢ selected ∶ U u
  typed-selected = call large (universe′ u) a

  partial : Γ ⊢ again ∶ Pi selected (ren suc selected)
  partial = apply′ small typed-selected

  necessary : Γ ⊢ number ∶ selected → In (env Γ) selected A
  necessary assigned = unique assigned typed-number

  sufficient : In (env Γ) selected A → Γ ⊢ number ∶ selected
  sufficient p = convert typed-number typed-selected (reverse p)

  returned : Γ ⊢ number ∶ selected → Γ ⊢ App again number ∶ A
  returned assigned = convert (call small typed-selected assigned) a (necessary assigned)

identityAt : Nat → Term
identityAt u = Lam (U u) (Pi (var 0) (var 1)) (Lam (var 0) (var 1) (var 0))

identityTyped : ∀ {Γ} u → Γ ⊢ identityAt u ∶ unaryType u
identityTyped u = lambda (universe′ u) (product (variable′ hereP) (variable′ (skipP hereP)))
                         (lambda (variable′ hereP) (variable′ (skipP hereP)) (variable′ hereP))

identityCall : ∀ {Γ} u A x → In Γ (App (App (identityAt u) A) x) x
identityCall u A x = trans (appEq (asEquation betaR) (raw equal)) (asEquation betaR)

module Transparent {u : Nat} {Γ : Context} {A x : Term} (a : Γ ⊢ A ∶ U u) (v : Γ ⊢ x ∶ A) where
  open TwoLevels a v (identityTyped u) (identityTyped (suc u))

  answer : Γ ⊢ number ∶ selected
  answer = sufficient (identityCall (suc u) (U u) A)

  result : Γ ⊢ App again number ∶ A
  result = returned answer

  computes : In (env Γ) (App again number) x
  computes = trans (identityCall u selected number) (identityCall u A x)

-- E : U 0, x : E. Applying f at the carrier U 0 produces a type for x.
module Example where
  open import FunctionNormalization using (outcome; accepted; rejected; module WithBudget)
  open WithBudget 4 using (replay)

  base = arguments 0 1
  id1 = identityAt 1
  expected = App (App (var 0) (U 0)) (var 2)

  checked-body : outcome (replay (local base (unaryType 1) id1) expected (var 1)) ≡ accepted
  checked-body = refl

  opaque-input : outcome (replay (param base (unaryType 1)) expected (var 1)) ≡ rejected
  opaque-input = refl

  -- E : U 0, F : U 0, e : E. The result of the selector at U 0 is a type.
  twoTypes = param (param (param nil (U 0)) (U 0)) (var 1)
  selector : Term → Term
  selector value = Lam (U 1) (Pi (var 0) (Pi (var 1) (var 2)))
               (Lam (var 0) (Pi (var 1) (var 2)) (Lam (var 1) (var 2) value))
  atTwoTypes : Term → Term
  atTwoTypes f = App (App (App f (U 0)) (var 2)) (var 1)

  first-type : outcome (replay twoTypes (atTwoTypes (selector (var 1))) (var 0)) ≡ accepted
  first-type = refl

  second-type : outcome (replay twoTypes (atTwoTypes (selector (var 0))) (var 0)) ≡ rejected
  second-type = refl
