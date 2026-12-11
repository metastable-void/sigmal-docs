{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ConstructorExport where

open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import FunctionTerms
open import FunctionConversion using (U)
open import FunctionBinders using (Header; bind; result; signature; subHeader; bodyContext; module AnonymousArrow)
open import FunctionTyping using (param; nil)
open import FunctionChecking using (Decide; yes; no)
open import FunctionNormalization using (absurd; module WithBudget; Outcome; outcome; accepted; rejected)
open import ConstructorScope using (remove; undo; undo-term)

-- The index binders were introduced after the parameters. Raising the whole
-- constructor signature crosses those indices while respecting its own binders.
raiseBy : Nat → Term → Term
raiseBy zero t = t
raiseBy (suc n) t = ren suc (raiseBy n t)

weaken-injective : ∀ {t u} → ren suc t ≡ ren suc u → t ≡ u
weaken-injective {t} {u} p = sym (undo-term 0 t) ∙ (cong (sub (undo 0)) p ∙ undo-term 0 u)

raise-injective : ∀ n {t u} → raiseBy n t ≡ raiseBy n u → t ≡ u
raise-injective zero p = p
raise-injective (suc n) p = raise-injective n (weaken-injective p)

Preimage : Nat → Term → Set
Preimage n t = Σ Term (λ u → raiseBy n u ≡ t)

lower : ∀ n t → Decide (Preimage n t)
lower zero t = yes (t , refl)
lower (suc n) t with remove 0 t
... | no missing = no (λ { (u , eq) → missing (raiseBy n u , eq) })
... | yes (v , step) with lower n v
...   | yes (u , eq) = yes (u , cong (ren suc) eq ∙ step)
...   | no missing = no (λ { (u , eq) → missing (u , weaken-injective (eq ∙ sym step)) })

lowered : Nat → Term → Maybe Term
lowered n t with lower n t
... | yes (u , _) = just u
... | no _ = nothing

round-trip : ∀ n t → lowered n (raiseBy n t) ≡ just t
round-trip n t with lower n (raiseBy n t)
... | no missing = absurd (missing (t , refl))
... | yes (u , eq) = cong just (raise-injective n eq)

arity : Header → Nat
arity (result _) = 0
arity (bind _ rest) = suc (arity rest)

-- The family header was resolved before self entered scope. The constructor
-- body already has self, followed by every header binder, in scope.
closePrefix : Ren → Nat → Header → Term → Maybe Term
closePrefix ρ zero h t = lowered (arity h) t
closePrefix ρ (suc n) (result _) t = nothing
closePrefix ρ (suc n) (bind A rest) t with closePrefix (liftR inner ρ) n rest t
... | nothing = nothing
... | just u = just (Pi (ren ρ A) u)

constructorType : Nat → Header → Header → Maybe Term
constructorType params h fields = closePrefix suc params h (signature fields)

module Transfer where
  -- T : U 0, F : T → U 0.
  surroundings = param (param nil (U 0)) (Pi (var 0) (U 0))
  fiber : Nat → Nat → Term
  fiber f i = App (var f) (var i)
  header = bind (var 1) (bind (fiber 1 0) (bind (var 3) (bind (fiber 3 0) (result (U 0)))))
  withSelf = param surroundings (signature header)
  headerScope = bodyContext withSelf (subHeader (λ i → var (suc i)) header)

  at : Nat → Nat → Nat → Nat → Term → Term
  at d a x b y = App (App (App (App (var d) (var a)) (var x)) (var b)) y

  -- Fields start under j, i, mark, tag, Transfer, F, T. At the type of
  -- adapt, the nearer fields are payload and k. Tag is at 5 and i at 3.
  fields : Nat → Term → Header
  fields input endpoint = bind (var 6) (bind (fiber 6 0)
    (bind (AnonymousArrow.arrow (fiber 7 input) (fiber 7 1))
          (result (at 7 6 5 2 endpoint))))

  -- The callable starts under Transfer, F, T and binds tag, mark, k,
  -- payload and adapt. The indices i and j are out of scope.
  callable = bind (var 2) (bind (fiber 2 0) (bind (var 4) (bind (fiber 4 0)
    (bind (AnonymousArrow.arrow (fiber 5 3) (fiber 5 1))
          (result (at 5 4 3 2 (var 1)))))))

  exported : constructorType 2 header (fields 5 (var 1)) ≡ just (signature callable)
  exported = refl

  with-index-in-domain : outcome (WithBudget.replay 0 headerScope (U 0) (signature (fields 3 (var 1)))) ≡ accepted
  with-index-in-domain = refl

  out-of-scope : constructorType 2 header (fields 3 (var 1)) ≡ nothing
  out-of-scope = refl

  -- Fresh client variables: adapt, payload, k, mark, tag, ctor, Transfer, F, T.
  call = App (at 5 4 3 2 (var 1)) (var 0)
  client : Maybe Term → Term → Maybe Outcome
  client nothing expected = nothing
  client (just ctorType) expected = just (outcome (WithBudget.replay 0 scope expected call))
    where scope = bodyContext (param withSelf ctorType) (subHeader (λ i → var (suc i)) callable)

  good = constructorType 2 header (fields 5 (var 1))
  result-index : client good (at 6 4 3 2 (var 1)) ≡ just accepted
  result-index = refl

  -- adapt mark is another term of F k. Its type alone cannot replace payload.
  same-fiber : client good (at 6 4 3 2 (App (var 0) (var 3))) ≡ just rejected
  same-fiber = refl

  formation : Maybe Term → Maybe Outcome
  formation nothing = nothing
  formation (just t) = just (outcome (WithBudget.replay 0 withSelf (U 0) t))

  -- Replacing the domain F tag with F k still gives a well-formed signature.
  wrongDomain = constructorType 2 header (fields 1 (var 1))
  domain-forms : formation wrongDomain ≡ just accepted
  domain-forms = refl
  domain-at-call : client wrongDomain (at 6 4 3 2 (var 1)) ≡ just rejected
  domain-at-call = refl

  -- k survives removal but has type T where the result index needs F k.
  scope-alone : formation (constructorType 2 header (fields 5 (var 2))) ≡ just rejected
  scope-alone = refl
