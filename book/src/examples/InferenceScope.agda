{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module InferenceScope where

open import Agda.Builtin.Sigma using (Σ; _,_)
open import FunctionTerms
open import FunctionConversion using (U; Empty; both; One; inside; here; later)
open import LocalDefinitions
open import FunctionTyping using (Context; env; nil; param; _⊢_∶_)
open import FunctionChecking using (Decide; yes; no; module ReplayEvidence)
open import FunctionNormalization using (Answer; Finished; finished; sameNormal; termEq;
                                         module WithBudget; bounded; Work; Budget; complete; exhausted)
open import FiniteTranslation using (subOne)
open import RecordFieldComparison using (Attempt; done; invalid; stopped; pending; decision; andThen)
open ReplayEvidence.Interface

-- A term from the outer context keeps its normal form under a fresh assumption.
weakenFinished : ∀ {Γ t} → Finished Γ t → Finished (assume Γ) (ren suc t)
weakenFinished {Γ} {t} n = finished stuck
  (expandShift (expand Γ) (expand (assume Γ)) (λ i → refl) t ∙
   cong (ren suc) (Finished.expandedAlready n))
  where
    retract : ∀ {v u} → v ≡ t → One v u → Empty
    retract refl p = Finished.normal n p
    stuck : ∀ {u} → One (ren suc t) u → Empty
    stuck p = retract (dropRaised (U 0) t) (subOne (single (U 0)) p)

shiftEquation : ∀ {Γ t u} → In Γ t u → In (assume Γ) (ren suc t) (ren suc u)
shiftEquation = renameIn suc (λ p → unfold (pastVar p))

-- The newest comparison binder comes first. Its domain may depend on the rest.
extended : Context → List Term → Context
extended Γ [] = Γ
extended Γ (D ∷ rest) = param (extended Γ rest) D

raise : List Term → Term → Term
raise [] t = t
raise (_ ∷ rest) t = ren suc (raise rest t)

lower : List Term → Term → Term
lower [] v = v
lower (_ ∷ rest) v = lower rest (v [ U 0 ])

retractScope : ∀ ds t → lower ds (raise ds t) ≡ t
retractScope [] t = refl
retractScope (_ ∷ ds) t rewrite dropRaised (U 0) (raise ds t) = retractScope ds t

Outer : List Term → Term → Set
Outer ds v = Σ Term (λ t → raise ds t ≡ v)

-- The trial replacement at a removed slot never becomes a source default.
strengthen : ∀ ds v → Decide (Outer ds v)
strengthen ds v with termEq (raise ds (lower ds v)) v
... | yes eq = yes (lower ds v , eq)
... | no diff = no (λ { (t , refl) → diff (cong (raise ds) (retractScope ds t)) })

raiseFinished : ∀ {Γ t} ds → Finished (env Γ) t → Finished (env (extended Γ ds)) (raise ds t)
raiseFinished [] n = n
raiseFinished {Γ} (_ ∷ ds) n = weakenFinished (raiseFinished {Γ} ds n)

raiseEquation : ∀ {Γ t u} ds → In (env Γ) t u → In (env (extended Γ ds)) (raise ds t) (raise ds u)
raiseEquation [] eq = eq
raiseEquation {Γ} (_ ∷ ds) eq = shiftEquation (raiseEquation {Γ} ds eq)

-- Any formed solution with a normal form passes the scope test, even when
-- the original equation used local aliases.
outerSolution : ∀ {Γ t i v} ds → Answer Γ t i → Finished (env (extended Γ ds)) v →
                In (env (extended Γ ds)) (raise ds t) v → Outer ds v
outerSolution {Γ} ds a n eq =
  Answer.value a , sameNormal (raiseFinished {Γ} ds (Answer.normalForm a)) n
    (trans (reverse (raiseEquation {Γ} ds (Answer.agrees a))) eq)

normalProduct : ∀ {Γ a b} → Finished Γ a → Finished (assume Γ) b → Finished Γ (Pi a b)
normalProduct a b = finished
  (λ { (inside (here p)) → Finished.normal a p
     ; (inside (later (here p))) → Finished.normal b p })
  (cong₂ Pi (Finished.expandedAlready a) (Finished.expandedAlready b))

-- An arrow adds one product on the path through successive codomains.
depth : Term → Nat
depth (Pi _ b) = suc (depth b)
depth _ = zero

depthRen : ∀ ρ t → depth (ren ρ t) ≡ depth t
depthRen ρ (var _) = refl
depthRen ρ (U _) = refl
depthRen ρ (node (constant _) end) = refl
depthRen ρ (Pi _ b) = cong suc (depthRen (liftR inner ρ) b)
depthRen ρ (Lam _ _ _) = refl
depthRen ρ (App _ _) = refl
depthRen ρ (Let _ _ _) = refl

notSuccessor : ∀ n → n ≡ suc n → Empty
notSuccessor zero ()
notSuccessor (suc n) eq = notSuccessor n (predecessors eq)
  where
    predecessors : ∀ {x y} → suc x ≡ suc y → x ≡ y
    predecessors refl = refl

-- The domain D can be any formed type in the same context as the proposed T.
noArrowCycle : ∀ {Γ T D i j} → Answer Γ T i → Answer Γ D j →
               In (env Γ) T (Pi D (ren suc T)) → Empty
noArrowCycle t d eq = notSuccessor (depth (Answer.value t))
  (cong depth same ∙ cong suc (depthRen suc (Answer.value t)))
  where
    same : Answer.value t ≡ Pi (Answer.value d) (ren suc (Answer.value t))
    same = sameNormal (Answer.normalForm t)
      (normalProduct (Answer.normalForm d) (weakenFinished (Answer.normalForm t)))
      (trans (reverse (Answer.agrees t))
             (trans eq (localPi (Answer.agrees d) (shiftEquation (Answer.agrees t)))))

arrow : Term → Term → Term
arrow D T = Pi D (ren suc T)

unshiftEquation : ∀ {Γ a b} → In (assume Γ) (ren suc a) (ren suc b) → In Γ a b
unshiftEquation {a = a} {b} eq =
  trans (reverse (raw (equality (dropRaised (U 0) a))))
        (trans (substIn (single (U 0)) (supply (U 0)) eq) (raw (equality (dropRaised (U 0) b))))

-- Compare the whole type of an identity argument with the required type.
incompatibleIdentity : ∀ {Γ A B D i j} → Answer Γ A i → Answer Γ D j →
                       In (env Γ) (arrow B B) (arrow A (arrow D A)) → Empty
incompatibleIdentity a d eq with localPiInjective eq
... | both domains codomains = noArrowCycle a d (trans (reverse domains) (unshiftEquation codomains))

-- Replay checks a proposed type again in the original scope.
record Solution (Γ : Context) (ds : List Term) (i : Nat) (v : Term) : Set where
  constructor solved
  field
    term : Term
    typing : Γ ⊢ term ∶ U i
    equation : In (env (extended Γ ds)) (raise ds term) v

solve : ∀ fuel Γ ds i v → Attempt (Solution Γ ds i v)
solve fuel Γ ds i v =
  andThen (decision (WithBudget.replay fuel (extended Γ ds) (U i) v)) λ checked →
    finish (bounded fuel (contextOK checked) (resultTerm checked))
  where
    finish : Work Budget (Answer (extended Γ ds) v i) → Attempt (Solution Γ ds i v)
    finish (exhausted e) = stopped e
    finish (complete a) with strengthen ds (Answer.value a)
    ... | no _ = invalid
    ... | yes (t , eq) = andThen (decision (WithBudget.replay fuel Γ (U i) t)) λ ok →
      done (solved t (resultTerm ok) (trans (raw (equality eq)) (reverse (Answer.agrees a))))

observe : ∀ {Γ ds i v} → Attempt (Solution Γ ds i v) → Attempt Term
observe result = andThen result λ s → done (Solution.term s)

-- Γ contains X : U 0; the equation adds T : U 0. A nested product adds
-- its own binder and shifts X and T once more in its codomain.
Γ = param nil (U 0)

escapes : observe (solve 0 Γ (U 0 ∷ []) 0 (Pi (var 0) (var 1))) ≡ invalid
escapes = refl

outerFunction : observe (solve 0 Γ (U 0 ∷ []) 0 (Pi (var 1) (var 2))) ≡ done (Pi (var 0) (var 1))
outerFunction = refl

-- The written argument T disappears when this constant type family reduces.
discard = App (Lam (U 0) (U 0) (var 2)) (var 0)

needsReduction : observe (solve 0 Γ (U 0 ∷ []) 0 discard) ≡ pending
needsReduction = refl

constantResult : observe (solve 1 Γ (U 0 ∷ []) 0 discard) ≡ done (var 0)
constantResult = refl

-- Compare under T : U 0 and then x : T. Dropping only x would leave T free.
twoBinders = var 0 ∷ U 0 ∷ []

earlierEscapes : observe (solve 0 Γ twoBinders 0 (var 1)) ≡ invalid
earlierEscapes = refl

outerUnderBoth : observe (solve 0 Γ twoBinders 0 (Pi (var 2) (var 3))) ≡ done (Pi (var 0) (var 1))
outerUnderBoth = refl
