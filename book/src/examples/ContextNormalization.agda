{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ContextNormalization where

open import FunctionTerms
open import FunctionConversion using (U; One; Seq; Path; stop; _then_; append; Join; meet; ordinaryJoin;
                                      Empty; both; inside; here; later; contractApp; contractLet)
open import LocalDefinitions using (Env; empty; assume; define; expand; unfolds; expandDischarged; In; expanded)
open import FunctionTyping using
  (Valid; _⊢_∶_; env; nil✓; Reduce; fromBody; betaR; letR; piDomain; piResult; lamDomain; lamResult; lamBody;
   function; operand; letType; letValue; insideLet)
open import FunctionNormalization using (Terminates; allSteps; FiniteTermination; Finished; finished; sameNormal;
                                         outcome; accepted; rejected; module WithBudget)
open import FunctionTarget using (Beta; Backwards; encoded; rawAccessible)
import FunctionTarget as PTS
open import FiniteTranslation using
  (Bare; unused; encode; encodeSingle; renEncode; subOne; simulate;
   Plus; first; asSeq; plug; inFrame; inInitializer)
import FiniteTranslation as Target
open import LocalUnfolding using (Cause; lookup; contraction; cause; UnfoldsTo; unfoldingTerminates)
open import Agda.Builtin.Sigma using (_,_)
open import WellFounded using (Acc; intro; wfRec)

translate : Env → Term → Term
translate Γ t = encode (sub (expand Γ) t)

-- Expanding the local binder gives the very body that the target lambda encloses.
letBody : ∀ Γ A v t → translate Γ (Let A v t) ≡
          App (Bare (translate Γ A) (translate (define Γ v) t)) (translate Γ v)
letBody Γ A v t = cong (λ b → App (Bare (translate Γ A) b) (translate Γ v))
  (cong (ren suc) (sym (encodeSingle (sub (expand (assume Γ)) t) (sub (expand Γ) v))) ∙
   (cong (λ b → ren suc (encode b)) (sym (subSingle (expand Γ) t v)) ∙
   (sym (renEncode suc (sub (expand Γ) (t [ v ]))) ∙ cong encode (expandDischarged Γ v t))))

Motion : Cause → Term → Term → Set
Motion lookup t u = t ≡ u
Motion contraction t u = Plus t u

frame : ∀ c f {t u} → Motion c t u → Motion c (plug f t) (plug f u)
frame lookup f = cong (plug f)
frame contraction f = inFrame f

-- A changed initializer takes a step even if its binder has no uses.
initializer : ∀ c A t {v w} → Motion c v w →
              Motion c (unused A v (t [ v ])) (unused A w (t [ w ]))
initializer lookup A t = cong (λ v → unused A v (t [ v ]))
initializer contraction A t = inInitializer A t

align : ∀ c {a b t u} → a ≡ t → b ≡ u → Motion c t u → Motion c a b
align c refl refl p = p

simulateIn : ∀ {Γ t u} (r : Reduce Γ t u) → Motion (cause r) (translate Γ t) (translate Γ u)
simulateIn (fromBody b) = cong encode (unfolds b)
simulateIn {Γ} (betaR {A} {B} {t} {a}) = simulate (subOne (expand Γ) (contractApp {A} {B} {t} {a}))
simulateIn {Γ} (letR {A} {v} {t}) = simulate (subOne (expand Γ) (contractLet {A} {v} {t}))
simulateIn (piDomain r) = frame (cause r) (Target.piDomain _) (simulateIn r)
simulateIn (piResult r) = frame (cause r) (Target.piBody _) (simulateIn r)
simulateIn (lamDomain r) = frame (cause r) (Target.bareDomain _) (simulateIn r)
simulateIn (lamResult r) = frame (cause r) (Target.bareBody _)
  (frame (cause r) (Target.function _) (frame (cause r) (Target.bareDomain _) (simulateIn r)))
simulateIn (lamBody r) = frame (cause r) (Target.bareBody _) (frame (cause r) (Target.argument _) (simulateIn r))
simulateIn (function r) = frame (cause r) (Target.function _) (simulateIn r)
simulateIn (operand r) = frame (cause r) (Target.argument _) (simulateIn r)
simulateIn (letType r) = frame (cause r) (Target.function _) (frame (cause r) (Target.bareDomain _) (simulateIn r))
simulateIn {Γ} (letValue {A} {t = t} r) =
  initializer (cause r) (translate Γ A) (translate (assume Γ) t) (simulateIn r)
simulateIn {Γ} (insideLet {A} {v} {t} {u} r) =
  align (cause r) (letBody Γ A v t) (letBody Γ A v u)
    (frame (cause r) (Target.function (translate Γ v)) (frame (cause r) (Target.bareBody (translate Γ A)) (simulateIn r)))

SingleTargetStep TargetSteps : Term → Term → Set
SingleTargetStep u t = One t u
TargetSteps u t = Plus t u

-- Accessibility for single steps also justifies descent by a nonempty path.
mutual
  pathsAccessible : ∀ {t} → Acc SingleTargetStep t → Acc TargetSteps t
  pathsAccessible (intro t child) =
    intro t (λ { u (first p ps) → afterSteps (child _ p) ps })

  afterSteps : ∀ {t u} → Acc SingleTargetStep t → Seq t u → Acc TargetSteps u
  afterSteps a stop = pathsAccessible a
  afterSteps (intro t child) (p then ps) = afterSteps (child _ p) ps

startAt : ∀ {x t u} → t ≡ x → Plus t u → Plus x u
startAt refl p = p

-- A translated contraction resets the lookup weight. An unfolding keeps
-- the target fixed and descends in the source lookup relation.
AtTarget : Env → Term → Set
AtTarget Γ x = ∀ t → translate Γ t ≡ x → Terminates Γ t

targetStep : ∀ Γ x → (∀ y → Plus x y → AtTarget Γ y) → AtTarget Γ x
targetStep Γ x targetChild t =
  wfRec Term (UnfoldsTo Γ) P step t (unfoldingTerminates Γ t)
  where
    P : Term → Set
    P t = translate Γ t ≡ x → Terminates Γ t

    step : ∀ t → (∀ u → UnfoldsTo Γ u t → P u) → P t
    step t lookupChild atTarget = allSteps descend
      where
        descend : ∀ {u} → Reduce Γ t u → Terminates Γ u
        descend {u} r with cause r in why | simulateIn r
        ... | contraction | steps = targetChild _ (startAt atTarget steps) u refl
        ... | lookup | same = lookupChild u (r , why) (sym same ∙ atTarget)

fromTarget : ∀ Γ t → Acc (Backwards Beta) (translate Γ t) → Terminates Γ t
fromTarget Γ t acc = wfRec Term TargetSteps (AtTarget Γ) (targetStep Γ) (translate Γ t)
  (pathsAccessible (rawAccessible (encoded (sub (expand Γ) t)) acc)) t refl

typedTermination : (∀ {Γ t i} → Valid Γ → Γ ⊢ t ∶ U i →
                    Acc (Backwards Beta) (translate (env Γ) t)) → FiniteTermination
typedTermination targetNormalizes {Γ} {t} g p = fromTarget (env Γ) t (targetNormalizes g p)

-- A source conversion has a common reduct after expanding its context.
translatedSeq : ∀ {a b} → Seq a b → Seq (encode a) (encode b)
translatedSeq stop = stop
translatedSeq (p then ps) = append (asSeq (simulate p)) (translatedSeq ps)

betaPath : ∀ {t u} → PTS.Target t → Seq t u → Path Beta t u
betaPath grammar stop = stop
betaPath grammar (p then ps) with PTS.targetStep grammar p
... | both step result = step then betaPath result ps

conversionPreserved : ∀ {Γ a b} → In Γ a b → Join (Path Beta) (translate Γ a) (translate Γ b)
conversionPreserved {Γ} {a} {b} eq with ordinaryJoin (expanded eq)
... | meet m left right = meet (encode m)
  (betaPath (encoded (sub (expand Γ) a)) (translatedSeq left))
  (betaPath (encoded (sub (expand Γ) b)) (translatedSeq right))

-- The converse fails on raw input. Identity at its declared domain checks.
-- Changing the result annotation gives a type error with the same target reduct.
module ResultAnnotation where
  identity : Nat → Term
  identity i = Lam (U 0) (U i) (var 0)

  correct : outcome (WithBudget.infer 0 nil✓ (identity 0)) ≡ accepted
  correct = refl

  wrong : outcome (WithBudget.infer 0 nil✓ (identity 1)) ≡ rejected
  wrong = refl

  normal : ∀ i → Finished empty (identity i)
  normal i = finished stuck refl
    where
      stuck : ∀ {u} → One (identity i) u → Empty
      stuck (inside (here (inside ())))
      stuck (inside (later (here (inside ()))))
      stuck (inside (later (later (here ()))))

  sourceDistinct : In empty (identity 0) (identity 1) → Empty
  sourceDistinct conv with sameNormal (normal 0) (normal 1) conv
  ... | ()

  commonTarget : Join (Path Beta) (translate empty (identity 0)) (translate empty (identity 1))
  commonTarget = meet (Bare (U 1) (var 0))
    (PTS.lamBody PTS.beta then stop) (PTS.lamBody PTS.beta then stop)
