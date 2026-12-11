{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module FunctionNormalization where

open import FunctionTerms
open import Agda.Builtin.Nat using (_+_)
open import FunctionConversion hiding (product)
import FunctionConversion as Raw
open import LocalDefinitions
open import FunctionTyping hiding (function)
import FunctionTyping as Ty
open import FunctionChecking
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

absurd : ∀ {P : Set} → Empty → P
absurd ()

-- A variable unfolds exactly at a definition in its own context.
data Read (Γ : Env) (i : Nat) : Set where
  bound : ∀ {v} → Body Γ i v → Read Γ i
  rigid : expand Γ i ≡ var i → Read Γ i

readVar : ∀ Γ i → Read Γ i
readVar empty i = rigid refl
readVar (define Γ w) zero = bound newest
readVar (assume Γ) zero = rigid refl
readVar (assume Γ) (suc i) with readVar Γ i
... | bound p = bound (pastVar p)
... | rigid stays = rigid (cong (ren suc) stays)
readVar (define Γ w) (suc i) with readVar Γ i
... | bound p = bound (pastDef p)
... | rigid stays = rigid (cong (ren suc) stays)

-- A finished result is irreducible by ordinary beta/let and contains no defined variables.
record Finished (Γ : Env) (t : Term) : Set where
  constructor finished
  field
    normal : ∀ {u} → One t u → Empty
    expandedAlready : sub (expand Γ) t ≡ t
open Finished

data Next (Γ : Env) (t : Term) : Set where
  advance : ∀ {u} → Reduce Γ t u → Next Γ t
  halt : Finished Γ t → Next Γ t

notLambda : Term → Set
notLambda t = ∀ {A B b} → t ≡ Lam A B b → Empty

data LambdaView (t : Term) : Set where
  isLambda : ∀ A B b → t ≡ Lam A B b → LambdaView t
  other : notLambda t → LambdaView t

lambdaView : ∀ t → LambdaView t
lambdaView (Lam A B b) = isLambda A B b refl
lambdaView (var _) = other (λ ())
lambdaView (U _) = other (λ ())
lambdaView (node (constant _) end) = other (λ ())
lambdaView (Pi _ _) = other (λ ())
lambdaView (App _ _) = other (λ ())
lambdaView (Let _ _ _) = other (λ ())

cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {a a′ b b′ c c′} →
        a ≡ a′ → b ≡ b′ → c ≡ c′ → f a b c ≡ f a′ b′ c′
cong₃ f refl refl refl = refl

next : ∀ Γ t → Next Γ t
next Γ (var i) with readVar Γ i
... | bound p = advance (fromBody p)
... | rigid eq = halt (finished (λ ()) eq)
next Γ (U i) = halt (finished (λ { (inside ()) }) refl)
next Γ (node (constant c) end) = halt (finished (λ { (inside ()) }) refl)
next Γ (Let _ _ _) = advance letR
next Γ (Pi A B) with next Γ A
... | advance p = advance (piDomain p)
... | halt x with next (assume Γ) B
...   | advance p = advance (piResult p)
...   | halt y = halt (finished stuck (cong₂ Pi (expandedAlready x) (expandedAlready y)))
  where
    stuck : ∀ {u} → One (Pi A B) u → Empty
    stuck (inside (here p)) = normal x p
    stuck (inside (later (here p))) = normal y p
next Γ (Lam A B t) with next Γ A
... | advance p = advance (lamDomain p)
... | halt x with next (assume Γ) B
...   | advance p = advance (lamResult p)
...   | halt y with next (assume Γ) t
...     | advance p = advance (lamBody p)
...     | halt z = halt (finished stuck (cong₃ Lam (expandedAlready x) (expandedAlready y) (expandedAlready z)))
  where
    stuck : ∀ {u} → One (Lam A B t) u → Empty
    stuck (inside (here p)) = normal x p
    stuck (inside (later (here p))) = normal y p
    stuck (inside (later (later (here p)))) = normal z p
next Γ (App f a) with lambdaView f
... | isLambda A B t refl = advance betaR
... | other never with next Γ f
...   | advance p = advance (Ty.function p)
...   | halt x with next Γ a
...     | advance p = advance (operand p)
...     | halt y = halt (finished stuck (cong₂ App (expandedAlready x) (expandedAlready y)))
  where
    stuck : ∀ {u} → One (App f a) u → Empty
    stuck contractApp = never refl
    stuck (inside (here p)) = normal x p
    stuck (inside (later (here p))) = normal y p

-- Structural equality includes the annotations. Binders already use de Bruijn indices.
natEq : (i j : Nat) → Decide (i ≡ j)
natEq zero zero = yes refl
natEq zero (suc j) = no (λ ())
natEq (suc i) zero = no (λ ())
natEq (suc i) (suc j) with natEq i j
... | yes same = yes (cong suc same)
... | no diff = no (λ { refl → diff refl })

kind : Form → Nat
kind (universe _) = 0
kind (constant _) = 1
kind pi = 2
kind lam = 3
kind app = 4
kind def = 5

payload : Form → Nat
payload (universe i) = i
payload (constant c) = c
payload _ = 0

fromTag : Nat → Nat → Form
fromTag 0 i = universe i
fromTag 1 i = constant i
fromTag 2 _ = pi
fromTag 3 _ = lam
fromTag 4 _ = app
fromTag _ _ = def

tagReturns : ∀ f → fromTag (kind f) (payload f) ≡ f
tagReturns (universe _) = refl
tagReturns (constant _) = refl
tagReturns pi = refl
tagReturns lam = refl
tagReturns app = refl
tagReturns def = refl

formEq : ∀ f g → Decide (f ≡ g)
formEq f g with natEq (kind f) (kind g) | natEq (payload f) (payload g)
... | no diff | _ = no (λ e → diff (cong kind e))
... | yes _ | no diff = no (λ e → diff (cong payload e))
... | yes k | yes p = yes (sym (tagReturns f) ∙ (cong₂ fromTag k p ∙ tagReturns g))

asList : ∀ {ds} → Fields ds → List Term
asList end = []
asList (t ▹ ts) = t ∷ asList ts

children : Term → List Term
children (var _) = []
children (node _ ts) = asList ts

listInjective : ∀ {ds} (ts us : Fields ds) → asList ts ≡ asList us → ts ≡ us
listInjective end end refl = refl
listInjective (t ▹ ts) (u ▹ us) p with split p
  where
    split : ∀ {x y : Term} {xs ys} → x ∷ xs ≡ y ∷ ys → Both (x ≡ y) (xs ≡ ys)
    split refl = both refl refl
... | both h tl = cong₂ _▹_ h (listInjective ts us tl)

fieldHead : ∀ {d ds} → Fields (d ∷ ds) → Term
fieldHead (t ▹ _) = t

fieldTail : ∀ {d ds} → Fields (d ∷ ds) → Fields ds
fieldTail (_ ▹ ts) = ts

mutual
  termEq : ∀ t u → Decide (t ≡ u)
  termEq (var i) (var j) with natEq i j
  ... | yes eq = yes (cong var eq)
  ... | no diff = no (λ { refl → diff refl })
  termEq (var _) (node _ _) = no (λ ())
  termEq (node _ _) (var _) = no (λ ())
  termEq (node f ts) (node g us) with formEq f g
  ... | no diff = no (λ { refl → diff refl })
  ... | yes refl with fieldsEq ts us
  ...   | yes eq = yes (cong (node f) eq)
  ...   | no diff = no (λ e → diff (listInjective ts us (cong children e)))

  fieldsEq : ∀ {ds} (ts us : Fields ds) → Decide (ts ≡ us)
  fieldsEq end end = yes refl
  fieldsEq (t ▹ ts) (u ▹ us) with termEq t u | fieldsEq ts us
  ... | no diff | _ = no (λ e → diff (cong fieldHead e))
  ... | yes _ | no diff = no (λ e → diff (cong fieldTail e))
  ... | yes h | yes tl = yes (cong₂ _▹_ h tl)

-- Accessibility is the termination premise for checked terms. Each recursive call
-- follows one actual reduction, including unfolding a local variable.
data Terminates (Γ : Env) (t : Term) : Set where
  allSteps : (∀ {u} → Reduce Γ t u → Terminates Γ u) → Terminates Γ t

record NormalAt (Γ : Context) (t A : Term) : Set where
  pattern
  constructor answer
  field
    value : Term
    proof : Γ ⊢ value ∶ A
    normalForm : Finished (env Γ) value
    agrees : In (env Γ) t value

-- Inference requests normal forms of types at a known universe.
Answer : Context → Term → Nat → Set
Answer Γ t i = NormalAt Γ t (U i)
module Answer {Γ : Context} {t : Term} {i : Nat} (a : Answer Γ t i) where
  open NormalAt a public
open NormalAt

prependStep : ∀ {Γ t u A} → Reduce (env Γ) t u → NormalAt Γ u A → NormalAt Γ t A
prependStep r (answer v p n eq) = answer v p n (trans (asEquation r) eq)

normalize : ∀ {Γ t A} → Valid Γ → Γ ⊢ t ∶ A → Terminates (env Γ) t → NormalAt Γ t A
normalize {Γ} {t} g typing (allSteps smaller) with next (env Γ) t
... | halt ready = answer t typing ready (raw equal)
... | advance p = prependStep p (normalize g (preserve g typing p) (smaller p))

still : ∀ {Γ t u} → Finished Γ t → Seq t u → t ≡ u
still n stop = refl
still n (r then _) = absurd (normal n r)

sameNormal : ∀ {Γ t u} → Finished Γ t → Finished Γ u → In Γ t u → t ≡ u
sameNormal p q e with ordinaryJoin
  (chain (back (equality (expandedAlready p))) (chain (expanded e) (equality (expandedAlready q))))
... | meet _ left right = still p left ∙ sym (still q right)

toRaw : ∀ {Γ t u} → Finished Γ t → In Γ t u → t ≈ sub (expand Γ) u
toRaw p eq = chain (back (equality (expandedAlready p))) (expanded eq)

sortShape : ∀ {Γ t i} → Finished Γ t → In Γ t (U i) → t ≡ U i
sortShape n eq with commonReduct (toRaw n eq)
... | meet _ left right = still n (ordinarySteps left) ∙ universeSteps right

data IsPi : Term → Set where
  isPi : ∀ A B → IsPi (Pi A B)

piShape : ∀ {Γ t A B} → Finished Γ t → In Γ t (Pi A B) → IsPi t
piShape n eq with commonReduct (toRaw n eq)
... | meet _ left right with piSteps right | still n (ordinarySteps left)
...   | Raw.product _ _ | refl = isPi _ _

data Which (t : Term) : Set where
  sort : ∀ i → t ≡ U i → Which t
  prod : ∀ A B → t ≡ Pi A B → Which t
  neither : (∀ {i} → t ≡ U i → Empty) → (IsPi t → Empty) → Which t

which : ∀ t → Which t
which (U i) = sort i refl
which (Pi A B) = prod A B refl
which (var _) = neither (λ ()) (λ ())
which (node (constant c) end) = neither (λ ()) (λ ())
which (Lam _ _ _) = neither (λ ()) (λ ())
which (App _ _) = neither (λ ()) (λ ())
which (Let _ _ _) = neither (λ ()) (λ ())

FiniteTermination : Set
FiniteTermination = ∀ {Γ t i} → Valid Γ → Γ ⊢ t ∶ U i → Terminates (env Γ) t

data Work (E P : Set) : Set where
  complete : P → Work E P
  exhausted : E → Work E P

-- Once the normal forms are available, these decisions use no service.
compareAnswers : ∀ {Γ t u A B} → NormalAt Γ t A → NormalAt Γ u B → Decide (In (env Γ) t u)
compareAnswers (answer t _ p et) (answer u _ q eu) with termEq t u
... | yes refl = yes (trans et (reverse eu))
... | no diff = no (λ e → diff (sameNormal p q (trans (reverse et) (trans e eu))))

sortAnswer : ∀ {Γ T i} → Answer Γ T i → Decide (SortHead Γ T)
sortAnswer (answer t _ n eq) with which t
... | sort i refl = yes (i , eq)
... | prod A B refl = no (λ { (_ , e) → conflict (sortShape n (trans (reverse eq) e)) })
  where
    conflict : ∀ {A B i} → Pi A B ≡ U i → Empty
    conflict ()
... | neither noSort _ = no (λ { (_ , e) → noSort (sortShape n (trans (reverse eq) e)) })

productAnswer : ∀ {Γ T i} → Answer Γ T i → Decide (ProductHead Γ T)
productAnswer (answer t p n eq) with which t
... | prod A B refl = yes (head A B (atLevel _ p) eq)
... | sort i refl = no (λ { (head _ _ _ e) → conflict (piShape n (trans (reverse eq) e)) })
  where
    conflict : ∀ {i} → IsPi (U i) → Empty
    conflict ()
... | neither _ noPi = no (λ { (head _ _ _ e) → noPi (piShape n (trans (reverse eq) e)) })

liftDecision : ∀ {E P} → Decide P → Judgment E P
liftDecision (yes p) = yes p
liftDecision (no absent) = no absent

module WithNormalForms {E : Set}
  (normalType : ∀ {Γ t} → Valid Γ → (p : Formed Γ t) → Work E (Answer Γ t (Formed.level p))) where

  conversion : Conversion E
  Conversion.compare conversion g a b with normalType g a | normalType g b
  ... | exhausted e | _ = incomplete e
  ... | complete _ | exhausted e = incomplete e
  ... | complete left | complete right = liftDecision (compareAnswers left right)
  Conversion.asSort conversion g a with normalType g a
  ... | exhausted e = incomplete e
  ... | complete answer′ = liftDecision (sortAnswer answer′)
  Conversion.asProduct conversion g a with normalType g a
  ... | exhausted e = incomplete e
  ... | complete answer′ = liftDecision (productAnswer answer′)

  open Check conversion public using (infer; replay)

module DecideTypes (termination : FiniteTermination) where
  unlimited : ∀ {Γ t} → Valid Γ → (p : Formed Γ t) → Work Empty (Answer Γ t (Formed.level p))
  unlimited g (atLevel i p) = complete (normalize g p (termination g p))
  open WithNormalForms unlimited public using (infer; replay)

-- This executable variant allows k steps per requested normal form.
-- Each yes or no still carries its evidence. A stopped query gives neither judgment.
data Budget : Set where
  limit : Budget

prependWork : ∀ {Γ t u A} → Reduce (env Γ) t u → Work Budget (NormalAt Γ u A) → Work Budget (NormalAt Γ t A)
prependWork r (exhausted e) = exhausted e
prependWork r (complete a) = complete (prependStep r a)

bounded : ∀ {Γ t A} → Nat → Valid Γ → Γ ⊢ t ∶ A → Work Budget (NormalAt Γ t A)
bounded {Γ} {t} k g p with next (env Γ) t
... | halt n = complete (answer t p n (raw equal))
... | advance reduction with k
...   | zero = exhausted limit
...   | suc j = prependWork reduction (bounded j g (preserve g p reduction))

-- Raising the allowance preserves a completed answer and its evidence.
extendBudget : ∀ {Γ t A} k extra (g : Valid Γ) (p : Γ ⊢ t ∶ A) (a : NormalAt Γ t A) →
               bounded k g p ≡ complete a → bounded (k + extra) g p ≡ complete a
extendBudget {Γ} {t} k extra g p a with next (env Γ) t
... | halt _ = λ eq → eq
... | advance r with k
...   | zero = λ ()
...   | suc j with bounded j g (preserve g p r) in atJ
...     | exhausted _ = λ ()
...     | complete b = λ eq → cong (prependWork r) (extendBudget j extra g (preserve g p r) b atJ) ∙ eq

-- Count the steps selected by next along an accessible reduction path.
sufficientBudget : ∀ {Γ t A} (g : Valid Γ) (p : Γ ⊢ t ∶ A) (h : Terminates (env Γ) t) →
                   Σ Nat (λ k → bounded k g p ≡ complete (normalize g p h))
sufficientBudget {Γ} {t} g p (allSteps smaller) with next (env Γ) t
... | halt _ = zero , refl
... | advance r with sufficientBudget g (preserve g p r) (smaller r)
...   | k , eq = suc k , cong (prependWork r) eq

module WithBudget (k : Nat) where
  service : ∀ {Γ t} → Valid Γ → (p : Formed Γ t) → Work Budget (Answer Γ t (Formed.level p))
  service g (atLevel i p) = bounded k g p
  open WithNormalForms service public using (infer; replay)

data Outcome : Set where accepted rejected unfinished : Outcome

outcome : ∀ {E P} → Judgment E P → Outcome
outcome (yes _) = accepted
outcome (no _) = rejected
outcome (incomplete _) = unfinished

-- Judgments for the same proposition cannot disagree, even across different allowances.
verdictAgreement : ∀ {E F P} (j : Judgment E P) (j′ : Judgment F P) →
                   outcome j ≡ accepted → outcome j′ ≡ rejected → Empty
verdictAgreement (yes p) (no refute) _ _ = refute p
verdictAgreement (yes _) (yes _) _ ()
verdictAgreement (yes _) (incomplete _) _ ()
verdictAgreement (no _) _ ()
verdictAgreement (incomplete _) _ ()

inferAgreement : ∀ k j {Γ} (g : Valid Γ) t →
                 outcome (WithBudget.infer k g t) ≡ accepted →
                 outcome (WithBudget.infer j g t) ≡ rejected → Empty
inferAgreement k j g t = verdictAgreement (WithBudget.infer k g t) (WithBudget.infer j g t)

replayAgreement : ∀ k j Γ T t → outcome (WithBudget.replay k Γ T t) ≡ accepted →
                  outcome (WithBudget.replay j Γ T t) ≡ rejected → Empty
replayAgreement k j Γ T t = verdictAgreement (WithBudget.replay k Γ T t) (WithBudget.replay j Γ T t)

aliasIdentity : Term
aliasIdentity = Let (U 1) (U 0) (Lam (var 0) (U 0) (var 0))

atZero : outcome (WithBudget.infer 0 nil✓ aliasIdentity) ≡ unfinished
atZero = refl

atOne : outcome (WithBudget.infer 1 nil✓ aliasIdentity) ≡ accepted
atOne = refl

aliasMismatch : Term
aliasMismatch = Let (U 1) (U 0) (Lam (var 0) (U 1) (var 0))

mismatchAtZero : outcome (WithBudget.infer 0 nil✓ aliasMismatch) ≡ unfinished
mismatchAtZero = refl

mismatchAtOne : outcome (WithBudget.infer 1 nil✓ aliasMismatch) ≡ rejected
mismatchAtOne = refl

badLambda : Term
badLambda = Lam (U 0) (U 0) (App (var 0) (var 0))

-- Naive normalization can loop on this raw input. Its body already fails typing.
selfStep : Reduce empty (App badLambda badLambda) (App badLambda badLambda)
selfStep = betaR

rejectBeforeReducing : outcome (WithBudget.infer 0 nil✓ (App badLambda badLambda)) ≡ rejected
rejectBeforeReducing = refl

-- The two checks inspect the same argument through a local alias for its function type.
useAlias : Term
useAlias = Let (U 1) (Pi (U 0) (U 0))
  (Lam (var 0) (Pi (U 0) (U 0)) (Lam (U 0) (U 0) (App (var 1) (var 0))))

throughAlias : outcome (WithBudget.infer 3 nil✓ useAlias) ≡ accepted
throughAlias = refl

-- Inferring a declared U 0 cannot make its initializer U 0 : U 1 fit.
wrongLevel : outcome (WithBudget.infer 3 nil✓ (Let (U 0) (U 0) (var 0))) ≡ rejected
wrongLevel = refl

-- The context supplies a small type A. Product formation never asks for an A.
module FixedProduct where
  domain = param nil (U 0)
  productType = Pi (var 0) (U 1)

  exact-level : outcome (WithBudget.replay 0 domain (U 2) productType) ≡ accepted
  exact-level = refl

  smaller-level : outcome (WithBudget.replay 0 domain (U 1) productType) ≡ rejected
  smaller-level = refl

-- Replay a result against each supplied dependency, even when its declared type stays U 1.
consumerType consumer : Term
consumerType = Pi (var 0) (U 0)
consumer = Lam (var 0) (U 0) (var 0)

replayAgainst : Context → Outcome
replayAgainst Γ = outcome (WithBudget.replay 4 Γ consumerType consumer)

sameDependency : replayAgainst (local nil (U 1) (U 0)) ≡ accepted
sameDependency = refl

changedDependency : replayAgainst (local nil (U 1) (Pi (U 0) (U 0))) ≡ rejected
changedDependency = refl

opaqueDependency : replayAgainst (param nil (U 1)) ≡ rejected
opaqueDependency = refl

invalidDependency : replayAgainst (local nil (U 0) (U 0)) ≡ rejected
invalidDependency = refl

module DiscardedDependency where
  -- The discard checks the function above and returns U 0.
  producer = Let consumerType consumer (U 0)

  raw-step : ∀ Γ → Reduce Γ producer (U 0)
  raw-step Γ = letR

  underProvider : Term → Outcome
  underProvider body = outcome (WithBudget.replay 4 (local nil (U 1) body) (U 1) producer)

  typeFunction = Pi (U 0) (U 0)
  alias = Let (U 1) (U 0) (var 0)

  original-provider : underProvider (U 0) ≡ accepted
  original-provider = refl

  equivalent-provider : underProvider alias ≡ accepted
  equivalent-provider = refl

  changed-provider : underProvider typeFunction ≡ rejected
  changed-provider = refl

  -- Both candidates check in the empty context. The two replayAgainst
  -- checks above distinguish them when a client uses the result as a type.
  closedCandidate : Term → Outcome
  closedCandidate candidate = outcome (WithBudget.replay 4 nil (U 1) candidate)

  old-result : closedCandidate (U 0) ≡ accepted
  old-result = refl

  other-result : closedCandidate typeFunction ≡ accepted
  other-result = refl

-- Two type fields and an item of the outer type, after name resolution.
twoCarriers : Context
twoCarriers = param (param (param nil (U 0)) (U 0)) (var 1)

outerItem : outcome (WithBudget.replay 0 twoCarriers (var 2) (var 0)) ≡ accepted
outerItem = refl

innerMismatch : outcome (WithBudget.replay 0 twoCarriers (var 1) (var 0)) ≡ rejected
innerMismatch = refl

-- One registration per scope. The outer registration is already known to
-- match U 0; first compare the registration in the inner scope.
module DefaultLookup where
  Γ = local nil (U 1) (U 0)
  contextOK : Valid Γ
  contextOK = local✓ nil✓ (universe′ 1) (universe′ 0)

  data Choice : Set where nearest outerScope pending : Choice

  lookupInner : ∀ {T} → Nat → Formed Γ T → Choice
  lookupInner k entry with Conversion.compare
    (WithNormalForms.conversion (WithBudget.service k)) contextOK entry (atLevel 1 (universe′ 0))
  ... | yes _ = nearest
  ... | no _ = outerScope
  ... | incomplete _ = pending

  alias : Formed Γ (var 0)
  alias = atLevel 1 (variable′ hereD)

  exhaustedComparison : lookupInner 0 alias ≡ pending
  exhaustedComparison = refl

  matchedAlias : lookupInner 1 alias ≡ nearest
  matchedAlias = refl

  unequalLevels : lookupInner 0 (atLevel 2 (universe′ 1)) ≡ outerScope
  unequalLevels = refl

-- The constructor result uses Box (I A), with I the ordinary identity on
-- small types. A completed comparison with the header argument A succeeds.
module ParameterPrefix where
  Γ = param nil (U 0)

  header : Formed Γ (var 0)
  header = atLevel 0 (variable′ hereP)

  argumentType : Formed Γ (App (Lam (U 0) (U 0) (var 0)) (var 0))
  argumentType = atLevel 0 (apply′ (lambda (universe′ 0) (universe′ 0) (variable′ hereP))
                                   (variable′ hereP))

  compareArgument : Nat → Outcome
  compareArgument k = outcome (Conversion.compare (WithNormalForms.conversion (WithBudget.service k))
                              (param✓ nil✓ (universe′ 0)) argumentType header)

  needsReduction : compareArgument 0 ≡ unfinished
  needsReduction = refl

  uniformArgument : compareArgument 1 ≡ accepted
  uniformArgument = refl

-- A closed expected type made from n successive local aliases of U 1.
module AliasAllowance where
  aliasChain : Nat → Term
  aliasChain zero = U 1
  aliasChain (suc n) = Let (U 2) (aliasChain n) (var 0)

  formed : ∀ n → nil ⊢ aliasChain n ∶ U 2
  formed zero = universe′ 1
  formed (suc n) = let′ (universe′ 2) (formed n) (variable′ hereD)

  -- Each let contraction spends one step of this request's allowance.
  short : ∀ k extra (p : nil ⊢ aliasChain (k + suc extra) ∶ U 2) →
          bounded k nil✓ p ≡ exhausted limit
  short zero extra p = refl
  short (suc k) extra p = cong (prependWork letR) (short k extra (preserve nil✓ p letR))

  enough : ∀ n (p : nil ⊢ aliasChain n ∶ U 2) →
           Σ (Answer nil (aliasChain n) 2)
             (λ a → Both (bounded n nil✓ p ≡ complete a) (value a ≡ U 1))
  enough zero p = _ , both refl refl
  enough (suc n) p with enough n (preserve nil✓ p letR)
  ... | a@(answer _ _ _ _) , both at-n same =
    prependStep letR a , both (cong (prependWork letR) at-n) same

  -- The final comparison of the same expected type can accept or reject.
  accept-at-four : outcome (WithBudget.replay 4 nil (aliasChain 4) (U 0)) ≡ accepted
  accept-at-four = refl

  reject-at-four : outcome (WithBudget.replay 4 nil (aliasChain 4) (U 1)) ≡ rejected
  reject-at-four = refl

  pending-accept : outcome (WithBudget.replay 3 nil (aliasChain 4) (U 0)) ≡ unfinished
  pending-accept = refl

  pending-reject : outcome (WithBudget.replay 3 nil (aliasChain 4) (U 1)) ≡ unfinished
  pending-reject = refl
