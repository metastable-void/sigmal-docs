{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module InitializerBudget where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawTerms true
open import RawConversion true using (U; One; inside)
open import RecordConversion using (run; next; nextFields; Next; halt; advance; prepend; Result)
open import RecordBudget using (Ready)
open import RawTyping true using (nil)
open import NestedTyping
open import NestedReduction using (validType)
open import NestedBudget using (Halts)

-- The strategy visits the annotation and initializer before contracting a let.
-- No assumption about the normal form of the body is needed.
afterStep : ∀ {t u} (p : One t u) {r : Result u} → Ready (prepend p r) → Ready r
afterStep p h refl = h refl

beforeStep : ∀ {t u} (p : One t u) {r : Result u} → Ready r → Ready (prepend p r)
beforeStep p {RecordConversion.exhausted} h _ = h refl
beforeStep p {RecordConversion.answer _ _ _} h ()

Finishes : Term → Set
Finishes t = Σ Nat (λ k → Ready (run k t))

infixr 5 _∷′_
data Each (P : Term → Set) : ∀ {ds} → Fields ds → Set where
  nil′ : Each P end
  _∷′_ : ∀ {d ds t} {xs : Fields ds} → P t → Each P xs → Each P (_▹_ {d} t xs)

-- At a halt there is no work left. Otherwise a bound on the next
-- state supplies a bound on the current one.
Earlier : ∀ {A : Set} {R : A → A → Set} (P : A → Set) (x : A) → Next R x → Set
Earlier P x (halt _) = P x
Earlier P x (advance {y} _) = P y → P x

oneEarlier : ∀ t → Earlier Finishes t (next t)
oneEarlier t with next t in eq
... | halt _ = 0 , finished
  where
    finished : Ready (run 0 t)
    finished rewrite eq = λ ()
... | advance {u} p = λ { (k , q) → suc k , ready k q }
  where
    ready : ∀ k → Ready (run k u) → Ready (run (suc k) t)
    ready k q rewrite eq = beforeStep p q

fieldsEarlier : ∀ {ds} (xs : Fields ds) → Earlier (Each Finishes) xs (nextFields xs)
fieldsEarlier end = nil′
fieldsEarlier (t ▹ ts) with next t | oneEarlier t
... | advance _ | before = λ { (x ∷′ rest) → before x ∷′ rest }
... | halt _ | done with nextFields ts | fieldsEarlier ts
...   | advance _ | before = λ { (_ ∷′ rest) → done ∷′ before rest }
...   | halt _ | rest = done ∷′ rest

children : ∀ b f xs → Ready (run b (node f xs)) → Each Finishes xs
children b f xs done with nextFields xs | fieldsEarlier xs
... | halt _ | ready = ready
children zero f xs done | advance p | before with done refl
... | ()
children (suc b) f xs done | advance {ys} p | before =
  before (children b f ys (afterStep (inside p) done))

initializer : ∀ b T t → Ready (run b (Let T t (U 0))) → Finishes t
initializer b T t done with children b def (T ▹ t ▹ U 0 ▹ end) done
... | _ ∷′ ready ∷′ _ = ready

-- The unused binding can have any finite level. Its body fixes
-- the level of the whole type at one.
AtOne : Set
AtOne = ∀ {Γ T} → Valid Γ → Γ ⊢ T ∶ U 1 → Finishes T

restrict : Halts → AtOne
restrict h g t = h g (atLevel 1 t)

termBudget : AtOne → ∀ {Γ t T} → Valid Γ → Γ ⊢ t ∶ T → Finishes t
termBudget h {t = t} {T} g p with validType g p
... | atLevel _ a with h g (let′ a p (universe′ 0))
...   | b , ready = initializer b T t ready

allLevels : AtOne → Halts
allLevels h g (atLevel _ a) = termBudget h g a

-- Close a type by binding its assumptions and retaining its local
-- definitions. The product can raise the level. The unused let resets it.
Closed : (Term → Set) → Set
Closed P = ∀ {T} → nil ⊢ T ∶ U 1 → P T

Below : (Term → Set) → Set
Below P = ∀ f xs → P (node f xs) → Each P xs

module Closure {P} (below : Below P) (closed : Closed P) where
  types : ∀ {Γ T i} → Valid Γ → Γ ⊢ T ∶ U i → P T
  types {T = T} {i} nil✓ t with below def (U i ▹ T ▹ U 0 ▹ end) (closed (let′ (universe′ i) t (universe′ 0)))
  ... | _ ∷′ done ∷′ _ = done
  types {T = T} (param✓ {A = A} g a) t with below pi (A ▹ T ▹ end) (types g (product a t))
  ... | _ ∷′ done ∷′ _ = done
  types {T = T} (local✓ {A = A} {v} g a x) t
    with below def (A ▹ v ▹ T ▹ end) (types g (let′ a x t))
  ... | _ ∷′ _ ∷′ done ∷′ _ = done

  checked : ∀ {Γ t T} → Valid Γ → Γ ⊢ t ∶ T → P t
  checked {t = t} {T} g p with validType g p
  ... | atLevel _ a with below def (T ▹ t ▹ U 0 ▹ end) (types g (let′ a p (universe′ 0)))
  ...   | _ ∷′ done ∷′ _ = done

smaller : Below Finishes
smaller f xs (b , ready) = children b f xs ready

fromClosed : Closed Finishes → Halts
fromClosed h g (atLevel _ a) = Closure.types smaller h g a

toClosed : Halts → Closed Finishes
toClosed h = restrict h nil✓

module Test where
  open import RawTyping true using (hereP; hereD)
  open import RecordConversion using (exhausted)

  -- X : U 4, Y : U 4 = X. First close Y, then bind X.
  body = Let (U 4) (var 0) (var 0)
  closedType = Pi (U 4) (Let (U 4) (var 0) body)
  wrapped = Let (U 5) closedType (U 0)
  high : nil ⊢ closedType ∶ U 5
  high = product (universe′ 4) (let′ (universe′ 4) (variable′ hereP)
    (let′ (universe′ 4) (variable′ hereD) (variable′ hereD)))
  low : nil ⊢ wrapped ∶ U 1
  low = let′ (universe′ 5) high (universe′ 0)
  short : run 2 wrapped ≡ exhausted
  short = refl
  enough : Ready (run 3 wrapped)
  enough ()
