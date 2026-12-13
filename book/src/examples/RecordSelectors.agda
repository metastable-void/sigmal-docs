{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordSelectors where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (_,_)
open import RawTerms true
open import RawConversion true using (U; Empty; Steps; stay; stop; subStep; confluent; meet)
open import RawTyping true using (Context; param; env; hereP; skipP; renames) renaming (nil to closed)
open import RawDefinitions true using (expand)
open import WellFounded using (_<_; z≤; s≤)
open import DeclarationCode using (index)
open import NestedConversion using (Meets; join)
open import NestedTyping
open import NestedPreservation using (many)
open import NestedTransport using (map; renameTyped; moves)
open import RecordReduction using (variable-only)
open import RecordConversion using (run; answer; exhausted)
open import InitializerBudget using (AtOne; termBudget)
open import ClosedRecords

-- Normalize once with a fresh type variable and distinct value inputs.
data Choice (n : Nat) (t : Term) : Set where
  picked : ∀ {i} → i < n → Steps t (var i) → Choice n t

choose : ∀ {Γ n t} → AtOne → Valid Γ → Inputs Γ → expand (env Γ) n ≡ var n →
         Γ ⊢ t ∶ var n → Choice n t
choose {Γ} {n} {t} h g ctx rigid p with termBudget h g p
... | b , ready with run b t
...   | exhausted = absurd (ready refl)
...   | answer v steps normal with atVariable {n = n} eq (classify g ctx (many g p steps) normal)
  where
    eq : Meets (var n) (expand (env Γ) n)
    eq rewrite rigid = join stop index stop index stop
...     | selects i = picked i steps

-- Every step survives substitution. The resulting path need not follow
-- the strategy that found the original one.
instantiate : ∀ σ {t u} → Steps t u → Steps (sub σ t) (sub σ u)
instantiate σ = map (sub σ) (subStep σ σ (λ i → stay (σ i)))

restore : ∀ σ ρ → (∀ i → σ (ρ i) ≡ var i) → ∀ f → sub σ (ren ρ f) ≡ f
restore σ ρ law f = subRen σ ρ var law f ∙ subId var (λ _ → refl) f

one two : Nat → Context
one u = param (param closed (U u)) (var 0)
two u = param (one u) (var 1)

one✓ : ∀ u → Valid (one u)
one✓ u = param✓ (param✓ nil✓ (universe′ u)) (variable′ hereP)

oneInput : ∀ u → Inputs (one u)
oneInput u hereP = input (s≤ z≤) (join stop index stop index stop) refl
oneInput u (skipP hereP) = canonical refl sortSelf (abstractType (skipP hereP))

twoInputs : ∀ u → Inputs (two u)
twoInputs u hereP = input (s≤ z≤) (join stop index stop index stop) refl
twoInputs u (skipP hereP) = input (s≤ (s≤ z≤)) (join stop index stop index stop) refl
twoInputs u (skipP (skipP hereP)) = canonical refl sortSelf (abstractType (skipP (skipP hereP)))

unaryType binaryType : Nat → Term
unaryType u = Pi (U u) (Pi (var 0) (var 1))
binaryType u = Pi (U u) (Pi (var 0) (Pi (var 1) (var 2)))

unary : ∀ {u f} → AtOne → closed ⊢ f ∶ unaryType u → ∀ A x → Steps (App (App f A) x) x
unary {u} {f} h p A x with choose h (one✓ u) (oneInput u) refl call
  where
    shift : Ren
    shift i = suc (suc i)
    call : one u ⊢ App (App (ren shift f) (var 1)) (var 0) ∶ var 1
    call = apply′ (apply′ (renameTyped (moves (renames (λ ()) (λ ())) (λ _ → refl)) p)
      (variable′ (skipP hereP))) (variable′ hereP)
... | picked (s≤ z≤) ps with instantiate (consSub x (single A)) ps
...   | q rewrite restore (consSub x (single A)) (λ i → suc (suc i)) (λ _ → refl) f = q

call : Term → Term → Term → Term → Term
call f A x y = App (App (App f A) x) y

data Uniform (f : Term) : Set where
  first : (∀ A x y → Steps (call f A x y) x) → Uniform f
  second : (∀ A x y → Steps (call f A x y) y) → Uniform f

binary : ∀ {u f} → AtOne → closed ⊢ f ∶ binaryType u → Uniform f
binary {u} {f} h p = result (choose h g (twoInputs u) refl applied)
  where
    g = param✓ (one✓ u) (variable′ (skipP hereP))
    shift : Ren
    shift i = suc (suc (suc i))
    t = call (ren shift f) (var 2) (var 1) (var 0)
    applied : two u ⊢ t ∶ var 2
    applied = apply′ (apply′ (apply′ (renameTyped (moves (renames (λ ()) (λ ())) (λ _ → refl)) p)
      (variable′ (skipP (skipP hereP)))) (variable′ (skipP hereP))) (variable′ hereP)

    σ : Term → Term → Term → Sub
    σ A x y = consSub y (consSub x (single A))
    atCall : ∀ {i} → Steps t (var i) → ∀ A x y → Steps (call f A x y) (σ A x y i)
    atCall ps A x y with instantiate (σ A x y) ps
    ... | q rewrite restore (σ A x y) shift (λ _ → refl) f = q

    result : Choice 2 t → Uniform f
    result (picked (s≤ z≤) ps) = second (atCall ps)
    result (picked (s≤ (s≤ z≤)) ps) = first (atCall ps)

-- The two claims cannot both hold, even without a termination premise.
exclusive : ∀ {f} → (∀ A x y → Steps (call f A x y) x) →
            (∀ A x y → Steps (call f A x y) y) → Empty
exclusive a b with confluent (a (var 2) (var 1) (var 0)) (b (var 2) (var 1) (var 0))
... | meet _ p q with sym (variable-only p) ∙ variable-only q
...   | ()

module Test where
  open import NestedReplay using (replay)
  open import RecordReplay using (accepted; rejected)

  -- The declaration puts key 9 first. The literal puts it last.
  pair = RCons on 9 (var 2) (RCons on 4 (var 3) (RNil on))
  entries = Rec on (4 ∷ 9 ∷ []) pair (var 0 ▹ var 1 ▹ end)
  pick : Nat → Term
  pick k = Lam (U 0) (Pi (var 0) (Pi (var 1) (var 2)))
    (Lam (var 0) (Pi (var 1) (var 2)) (Lam (var 1) (var 2) (Get on k entries)))

  checked : replay 0 closed (binaryType 0) (pick 9) ≡ accepted
  checked = refl
  missing : replay 0 closed (binaryType 0) (pick 5) ≡ rejected
  missing = refl

  open import Agda.Builtin.Maybe using (Maybe; just; nothing)
  resultOf : Nat → Maybe Term
  resultOf k with run 4 (call (pick k) (var 2) (var 1) (var 0))
  ... | answer v _ _ = just v
  ... | exhausted = nothing

  choseFirst : resultOf 9 ≡ just (var 1)
  choseFirst = refl
  choseSecond : resultOf 4 ≡ just (var 0)
  choseSecond = refl