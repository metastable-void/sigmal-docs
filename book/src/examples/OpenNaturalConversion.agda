{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module OpenNaturalConversion where

open import FunctionTerms using (_≡_; refl; sym; cong; cong₂; _∙_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import NaturalNormalForms using (Context; Type; nat; _⇒_; empty; extend; Var; here; there; Normal; Neutral)
import NaturalNormalForms as N
open import NaturalEvaluation using (Term; var; lam; app; bind; z; s; recN)
open import NaturalConversion using (Map; lift; names; terms; walk; cons; instantiate; openBody;
  shiftRen; shiftSub; fromEq; _≈_; same; flip; chain; applyC; recC; succC; lambdaC;
  beta; zeta; atZero; atSucc; identitySub)
open import NaturalConfluence using (_⇛_; Steps; common; renameOpen)
import NaturalConfluence as P
open import FunctionConversion using (stop; _then_; meet)

private variable
  Γ Δ Θ : Context
  A B : Type

mutual
  readNormal : Normal Γ A → Term Γ A
  readNormal (N.neutral e) = readNeutral e
  readNormal N.zero = z
  readNormal (N.succ n) = s (readNormal n)
  readNormal (N.lambda b) = lam (readNormal b)

  readNeutral : Neutral Γ A → Term Γ A
  readNeutral (N.var x) = var x
  readNeutral (N.app f a) = app (readNeutral f) (readNormal a)
  readNeutral (N.elim b f n) = recN (readNormal b) (readNormal f) (readNeutral n)

-- Even an arrow-valued stuck recursor keeps its head during comparison.
data Head {Γ : Context} : {A : Type} → Term Γ A → Set where
  variableH : (x : Var Γ A) → Head (var x)
  callH : (f : Term Γ (A ⇒ B)) (a : Term Γ A) → Head (app f a)
  recH : (b : Term Γ A) (f : Term Γ (nat ⇒ A ⇒ A)) (n : Term Γ nat) → Head (recN b f n)

head : (e : Neutral Γ A) → Head (readNeutral e)
head (N.var x) = variableH x
head (N.app f a) = callH _ _
head (N.elim b f n) = recH _ _ _

Fixed : Term Γ A → Set
Fixed t = ∀ {u} → t ⇛ u → t ≡ u

fixedCall : {f : Term Γ (A ⇒ B)} {a : Term Γ A} → Head f → Fixed f → Fixed a → Fixed (app f a)
fixedCall h ff fa (P.app′ p q) = cong₂ app (ff p) (fa q)
fixedCall () ff fa (P.call p q)

fixedRec : ∀ {b : Term Γ A} {f n} → Head n → Fixed b → Fixed f → Fixed n → Fixed (recN b f n)
fixedRec h fb ff fn (P.rec′ p q r) rewrite fb p | ff q | fn r = refl
fixedRec () fb ff fn (P.base p)
fixedRec () fb ff fn (P.step p q r)

mutual
  fixedNormal : (v : Normal Γ A) → Fixed (readNormal v)
  fixedNormal (N.neutral e) = fixedNeutral e
  fixedNormal N.zero P.zero′ = refl
  fixedNormal (N.succ n) (P.succ′ p) = cong s (fixedNormal n p)
  fixedNormal (N.lambda b) (P.lam′ p) = cong lam (fixedNormal b p)

  fixedNeutral : (e : Neutral Γ A) → Fixed (readNeutral e)
  fixedNeutral (N.var x) (P.variable′ .x) = refl
  fixedNeutral (N.app f a) = fixedCall (head f) (fixedNeutral f) (fixedNormal a)
  fixedNeutral (N.elim b f n) = fixedRec (head n) (fixedNormal b) (fixedNormal f) (fixedNeutral n)

fixedPath : {t u : Term Γ A} → Fixed t → Steps t u → t ≡ u
fixedPath h stop = refl
fixedPath h (p then ps) with h p
... | refl = fixedPath h ps

unique : (v w : Normal Γ A) → readNormal v ≈ readNormal w → readNormal v ≡ readNormal w
unique v w eq with common eq
... | meet _ l r = fixedPath (fixedNormal v) l ∙ sym (fixedPath (fixedNormal w) r)

record Answer (t : Term Γ A) : Set where
  constructor result
  pattern
  field
    form : Normal Γ A
    equation : t ≈ readNormal form
open Answer

-- At arrow type retain the original normal head as well as its behavior on arguments.
Reducible : (A : Type) → Term Γ A → Set
Reducible nat t = Answer t
Reducible {Γ} (A ⇒ B) t = Σ (Answer t) λ _ →
  ∀ {Δ} (ρ : Map Var Γ Δ) (a : Term Δ A) → Reducible A a → Reducible B (app (walk names ρ t) a)

answerOf : ∀ {t : Term Γ A} → Reducible A t → Answer t
answerOf {A = nat} r = r
answerOf {A = A ⇒ B} r = fst r

subEq : (σ : Map Term Γ Δ) {t u : Term Γ A} → t ≈ u → walk terms σ t ≈ walk terms σ u
subEq σ eq with common eq
... | meet v l r = P.fromCommon (meet (walk terms σ v) (send l) (send r))
  where
  send : ∀ {t u} → Steps t u → Steps (walk terms σ t) (walk terms σ u)
  send = P.under (walk terms σ) (P.subStep (λ x → P.stay (σ x)))

renameEq : (ρ : Map Var Γ Δ) {t u : Term Γ A} → t ≈ u → walk names ρ t ≈ walk names ρ u
renameEq ρ same = same
renameEq ρ (flip p) = flip (renameEq ρ p)
renameEq ρ (chain p q) = chain (renameEq ρ p) (renameEq ρ q)
renameEq ρ (succC p) = succC (renameEq ρ p)
renameEq ρ (lambdaC p) = lambdaC (renameEq (lift names ρ) p)
renameEq ρ (applyC p q) = applyC (renameEq ρ p) (renameEq ρ q)
renameEq ρ (NaturalConversion.letC p q) = NaturalConversion.letC (renameEq ρ p) (renameEq (lift names ρ) q)
renameEq ρ (recC b f n) = recC (renameEq ρ b) (renameEq ρ f) (renameEq ρ n)
renameEq ρ (beta b a) rewrite renameOpen ρ b a = beta _ _
renameEq ρ (zeta a b) rewrite renameOpen ρ b a = zeta _ _
renameEq ρ (atZero b f) = atZero _ _
renameEq ρ (atSucc b f n) = atSucc _ _ _

expand : {t u : Term Γ A} → t ≈ u → Reducible A u → Reducible A t
expand {A = nat} eq (result v p) = result v (chain eq p)
expand {A = A ⇒ B} eq (result v p , use) =
  result v (chain eq p) , λ ρ a ra → expand (applyC (renameEq ρ eq) same) (use ρ a ra)

mutual
  renameN : (ρ : Map Var Γ Δ) → Normal Γ A → Normal Δ A
  renameN ρ (N.neutral e) = N.neutral (renameE ρ e)
  renameN ρ N.zero = N.zero
  renameN ρ (N.succ n) = N.succ (renameN ρ n)
  renameN ρ (N.lambda b) = N.lambda (renameN (lift names ρ) b)

  renameE : (ρ : Map Var Γ Δ) → Neutral Γ A → Neutral Δ A
  renameE ρ (N.var x) = N.var (ρ x)
  renameE ρ (N.app f a) = N.app (renameE ρ f) (renameN ρ a)
  renameE ρ (N.elim b f n) = N.elim (renameN ρ b) (renameN ρ f) (renameE ρ n)

mutual
  readRenN : (ρ : Map Var Γ Δ) (v : Normal Γ A) → walk names ρ (readNormal v) ≡ readNormal (renameN ρ v)
  readRenN ρ (N.neutral e) = readRenE ρ e
  readRenN ρ N.zero = refl
  readRenN ρ (N.succ n) = cong s (readRenN ρ n)
  readRenN ρ (N.lambda b) = cong lam (readRenN (lift names ρ) b)

  readRenE : (ρ : Map Var Γ Δ) (e : Neutral Γ A) → walk names ρ (readNeutral e) ≡ readNeutral (renameE ρ e)
  readRenE ρ (N.var x) = refl
  readRenE ρ (N.app f a) = cong₂ app (readRenE ρ f) (readRenN ρ a)
  readRenE ρ (N.elim b f n) = NaturalConversion.cong₃ recN (readRenN ρ b) (readRenN ρ f) (readRenE ρ n)

renameAnswer : (ρ : Map Var Γ Δ) {t : Term Γ A} → Answer t → Answer (walk names ρ t)
renameAnswer ρ (result v p) = result (renameN ρ v) (chain (renameEq ρ p) (fromEq (readRenN ρ v)))

weaken : (ρ : Map Var Γ Δ) {t : Term Γ A} → Reducible A t → Reducible A (walk names ρ t)
weaken {A = nat} ρ a = renameAnswer ρ a
weaken {A = A ⇒ B} ρ {t} (nf , use) = renameAnswer ρ nf , λ θ a ra →
  expand (fromEq (cong (λ f → app f a) (NaturalConversion.AfterRename.fusion names
    {υ = λ x → θ (ρ x)} (λ _ → refl) t))) (use (λ x → θ (ρ x)) a ra)

reflect : (e : Neutral Γ A) → Reducible A (readNeutral e)
reflect {A = nat} e = result (N.neutral e) same
reflect {A = A ⇒ B} e = result (N.neutral e) same , λ ρ a ra →
  let arg = answerOf ra
  in expand (applyC (fromEq (readRenE ρ e)) (equation arg))
       (reflect {A = B} (N.app (renameE ρ e) (form arg)))

renameId : (t : Term Γ A) → walk names (λ x → x) t ≡ t
renameId t = sym (identitySub (λ _ → refl) (walk names (λ x → x) t)) ∙
  (NaturalConversion.AfterRename.fusion terms {υ = var} (λ _ → refl) t ∙ identitySub (λ _ → refl) t)

applyTo : {f : Term Γ (A ⇒ B)} {a : Term Γ A} → Reducible (A ⇒ B) f → Reducible A a → Reducible B (app f a)
applyTo {f = f} {a} rf ra = expand (fromEq (cong (λ g → app g a) (sym (renameId f))))
                                    (snd rf (λ x → x) a ra)

-- On a neutral scrutinee the branches still have normal forms, at any result type.
foldNormal : {b : Term Γ A} {f : Term Γ (nat ⇒ A ⇒ A)} →
  Reducible A b → Reducible (nat ⇒ A ⇒ A) f → (n : Normal Γ nat) →
  Reducible A (recN b f (readNormal n))
foldNormal rb rf N.zero = expand (atZero _ _) rb
foldNormal rb rf (N.succ n) = expand (atSucc _ _ _)
  (applyTo (applyTo rf (result n same)) (foldNormal rb rf n))
foldNormal rb rf (N.neutral e) =
  let b = answerOf rb
      f = answerOf rf
  in expand (recC (equation b) (equation f) same) (reflect (N.elim (form b) (form f) e))

Good : Map Term Γ Δ → Set
Good {Γ} σ = ∀ {A} (x : Var Γ A) → Reducible A (σ x)

extendGood : {σ : Map Term Γ Δ} {a : Term Δ A} → Good σ → Reducible A a → Good (cons a σ)
extendGood env ra here = ra
extendGood env ra (there x) = env x

liftGood : {σ : Map Term Γ Δ} → Good σ → Good (lift {A = A} terms σ)
liftGood env here = reflect (N.var here)
liftGood env (there x) = weaken there (env x)

renameBody : (ρ : Map Var Δ Θ) (σ : Map Term Γ Δ) (b : Term (extend Γ A) B) →
  walk names (lift names ρ) (walk terms (lift terms σ) b) ≡ walk terms (lift terms (λ x → walk names ρ (σ x))) b
renameBody ρ σ b = NaturalConversion.AfterSub.fusion names refl shiftRen
  {υ = lift terms (λ x → walk names ρ (σ x))}
  (λ { here → refl ; (there x) → shiftRen ρ (σ x) }) b

fundamental : (t : Term Γ A) {σ : Map Term Γ Δ} → Good σ → Reducible A (walk terms σ t)
fundamental (var x) env = env x
fundamental z env = result N.zero same
fundamental (s n) env with fundamental n env
... | result v p = result (N.succ v) (succC p)
fundamental (lam b) {σ} env = result (N.lambda (form body)) (lambdaC (equation body)) , applyBody
  where
  body = answerOf (fundamental b (liftGood env))
  applyBody : ∀ {Θ} (ρ : Map Var _ Θ) (a : Term Θ _) → Reducible _ a →
              Reducible _ (app (walk names ρ (walk terms σ (lam b))) a)
  applyBody ρ a ra = expand (chain (beta _ a)
    (fromEq (cong (λ t → instantiate t a) (renameBody ρ σ b) ∙
             openBody (λ x → walk names ρ (σ x)) b a)))
    (fundamental b (extendGood (λ x → weaken ρ (env x)) ra))
fundamental (app f a) env = applyTo (fundamental f env) (fundamental a env)
fundamental (bind a b) {σ} env = expand (chain (zeta _ _) (fromEq (openBody σ b (walk terms σ a))))
  (fundamental b (extendGood env (fundamental a env)))
fundamental (recN b f n) env with fundamental n env
... | result v p = expand (recC same same p) (foldNormal (fundamental b env) (fundamental f env) v)

normalize : (t : Term Γ A) → Answer t
normalize t = answerOf (expand (fromEq (sym (identitySub (λ _ → refl) t)))
                               (fundamental t (λ x → reflect (N.var x))))

nf : Term Γ A → Term Γ A
nf t = readNormal (form (normalize t))

nfEq : {t u : Term Γ A} → t ≈ u → nf t ≡ nf u
nfEq {t = t} {u} p with normalize t | normalize u
... | result v l | result w r = unique v w (chain (flip l) (chain p r))

nfSucc : (t : Term Γ nat) → nf (s t) ≡ s (nf t)
nfSucc t with normalize (s t) | normalize t
... | result v p | result w q = unique v (N.succ w) (chain (flip p) (succC q))

open import FunctionChecking using (Decide; yes; no; incomplete)
open import FunctionNormalization using (natEq)
open import Agda.Builtin.Nat using (Nat)

typeEq : (A B : Type) → Decide (A ≡ B)
typeEq nat nat = yes refl
typeEq nat (_ ⇒ _) = no (λ ())
typeEq (_ ⇒ _) nat = no (λ ())
typeEq (A ⇒ B) (C ⇒ D) with typeEq A C | typeEq B D
... | yes refl | yes refl = yes refl
... | no p | _ = no (λ { refl → p refl })
... | _ | no q = no (λ { refl → q refl })
... | incomplete () | _
... | _ | incomplete ()

open import Agda.Builtin.Maybe using (Maybe; nothing; just)
open import Agda.Builtin.Nat using (zero; suc)

selfType : (A : Type) → typeEq A A ≡ yes refl
selfType nat = refl
selfType (A ⇒ B) rewrite selfType A | selfType B = refl

index : Var Γ A → Nat
index here = zero
index (there x) = suc (index x)

mapMaybe : ∀ {X Y : Set} → (X → Y) → Maybe X → Maybe Y
mapMaybe f nothing = nothing
mapMaybe f (just x) = just (f x)

findVar : (Γ : Context) (A : Type) → Nat → Maybe (Var Γ A)
findVar empty A i = nothing
findVar (extend Γ B) A zero with typeEq B A
... | yes refl = just here
... | no _ = nothing
... | incomplete ()
findVar (extend Γ B) A (suc i) = mapMaybe there (findVar Γ A i)

found : (x : Var Γ A) → findVar Γ A (index x) ≡ just x
found (here {A = A}) rewrite selfType A = refl
found (there x) rewrite found x = refl

justInj : ∀ {X : Set} {x y : X} → just x ≡ just y → x ≡ y
justInj refl = refl

varEq : (x y : Var Γ A) → Decide (x ≡ y)
varEq {Γ} {A} x y with natEq (index x) (index y)
... | yes p = yes (justInj (sym (found x) ∙ (cong (findVar Γ A) p ∙ found y)))
... | no p = no (λ eq → p (cong index eq))
... | incomplete ()

tag : Term Γ A → Nat
tag (var _) = 0
tag z = 1
tag (s _) = 2
tag (lam _) = 3
tag (app _ _) = 4
tag (bind _ _) = 5
tag (recN _ _ _) = 6

-- Project at the requested domain. Equality of applications or lets then
-- gives equality of their two children without assuming proof irrelevance.
Pair : Set → Set → Set
Pair X Y = Σ X (λ _ → Y)

appAt : (A : Type) → Term Γ B → Maybe (Pair (Term Γ (A ⇒ B)) (Term Γ A))
appAt A (app {A = D} f a) with typeEq D A
... | yes refl = just (f , a)
... | no _ = nothing
... | incomplete ()
appAt A _ = nothing

appParts : ∀ {f g : Term Γ (A ⇒ B)} {a b} → app f a ≡ app g b → (f , a) ≡ (g , b)
appParts {A = A} p with cong (appAt A) p
... | q rewrite selfType A = justInj q

letAt : (A : Type) → Term Γ B → Maybe (Pair (Term Γ A) (Term (extend Γ A) B))
letAt A (bind {A = D} a b) with typeEq D A
... | yes refl = just (a , b)
... | no _ = nothing
... | incomplete ()
letAt A _ = nothing

letParts : ∀ {a c : Term Γ A} {b d : Term (extend Γ A) B} → bind a b ≡ bind c d → (a , b) ≡ (c , d)
letParts {A = A} p with cong (letAt A) p
... | q rewrite selfType A = justInj q

mutual
  sameTerm : (t u : Term Γ A) → Decide (t ≡ u)
  sameTerm t u with natEq (tag t) (tag u)
  ... | yes p = atTag t u p
  ... | no p = no (λ eq → p (cong tag eq))
  ... | incomplete ()

  atTag : (t u : Term Γ A) → tag t ≡ tag u → Decide (t ≡ u)
  atTag (var x) (var y) refl with varEq x y
  ... | yes refl = yes refl
  ... | no p = no (λ { refl → p refl })
  ... | incomplete ()
  atTag z z refl = yes refl
  atTag (s n) (s m) refl with sameTerm n m
  ... | yes refl = yes refl
  ... | no p = no (λ { refl → p refl })
  ... | incomplete ()
  atTag (lam b) (lam c) refl with sameTerm b c
  ... | yes refl = yes refl
  ... | no p = no (λ { refl → p refl })
  ... | incomplete ()
  atTag (app {A = A} f a) (app {A = B} g b) refl with typeEq A B
  ... | no neq = no (λ { refl → neq refl })
  ... | incomplete ()
  ... | yes refl with sameTerm f g | sameTerm a b
  ...   | yes refl | yes refl = yes refl
  ...   | no p | _ = no (λ e → p (cong fst (appParts e)))
  ...   | _ | no q = no (λ e → q (cong snd (appParts e)))
  ...   | incomplete () | _
  ...   | _ | incomplete ()
  atTag (bind {A = A} a b) (bind {A = B} c d) refl with typeEq A B
  ... | no neq = no (λ { refl → neq refl })
  ... | incomplete ()
  ... | yes refl with sameTerm a c | sameTerm b d
  ...   | yes refl | yes refl = yes refl
  ...   | no p | _ = no (λ e → p (cong fst (letParts e)))
  ...   | _ | no q = no (λ e → q (cong snd (letParts e)))
  ...   | incomplete () | _
  ...   | _ | incomplete ()
  atTag (recN b f n) (recN c g m) refl with sameTerm b c | sameTerm f g | sameTerm n m
  ... | yes refl | yes refl | yes refl = yes refl
  ... | no p | _ | _ = no (λ { refl → p refl })
  ... | _ | no q | _ = no (λ { refl → q refl })
  ... | _ | _ | no r = no (λ { refl → r refl })
  ... | incomplete () | _ | _
  ... | _ | incomplete () | _
  ... | _ | _ | incomplete ()

compareOpen : (t u : Term Γ A) → Decide (t ≈ u)
compareOpen t u with normalize t | normalize u
... | result v p | result w q with sameTerm (readNormal v) (readNormal w)
...   | yes eq = yes (chain p (chain (fromEq eq) (flip q)))
...   | no distinct = no (λ eq → distinct (unique v w (chain (flip p) (chain eq q))))
...   | incomplete ()

open import Agda.Builtin.Bool using (Bool; true; false)
open import NaturalConversion using (numeral)

accepts : ∀ {P} → Decide P → Bool
accepts (yes _) = true
accepts (no _) = false
accepts (incomplete ())

copyNat : Term Γ nat → Term Γ nat
copyNat = recN z (lam (lam (s (var here))))

-- Pointwise agreement at every numeral is a theorem by induction.
copyNumeral : (k : Nat) → copyNat {Γ} (numeral k) ≈ numeral k
copyNumeral zero = atZero _ _
copyNumeral (suc k) = chain (atSucc _ _ _)
  (chain (applyC (beta _ _) same) (chain (beta _ _) (succC (copyNumeral k))))

parameter : Term (extend empty nat) nat
parameter = var here

stuckComparison : accepts (compareOpen (copyNat parameter) parameter) ≡ false
stuckComparison = refl

closedFunctions : accepts (compareOpen (lam (copyNat parameter)) (lam parameter)) ≡ false
closedFunctions = refl

-- An open recursor can convert after normalizing a branch under both lambdas.
stepWithLet : Term Γ (nat ⇒ nat ⇒ nat)
stepWithLet = lam (lam (bind (var here) (s (var here))))

sameStuckHead : accepts (compareOpen (recN z stepWithLet parameter) (copyNat parameter)) ≡ true
sameStuckHead = refl

-- At a function result, keep the stuck eliminator distinct from its eta expansion.
identity : Term Γ (nat ⇒ nat)
identity = lam (var here)

stuckFunction : Term (extend empty nat) (nat ⇒ nat)
stuckFunction = recN identity (lam (lam (var here))) parameter

eta : Term Γ (A ⇒ B) → Term Γ (A ⇒ B)
eta f = lam (app (walk names there f) (var here))

etaDoesNotConvert : accepts (compareOpen stuckFunction (eta stuckFunction)) ≡ false
etaDoesNotConvert = refl

-- On a constructor the same recursion can compute a function and apply it.
computedCall : accepts (compareOpen (app (recN identity (lam (lam (var here))) (s z)) parameter) parameter) ≡ true
computedCall = refl
