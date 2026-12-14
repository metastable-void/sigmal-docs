{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ScalarInstance where

open import Agda.Builtin.Maybe using (just; nothing; Maybe)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import FamilyConstructors using (ready; _>>=_; Result)
open import FunctionTerms
open import FunctionConversion using (U)
open import FunctionTyping using (Context; param; Valid; param✓; _⊢_∶_; universe′; variable′;
                                 hereP; skipP; apply′; Assigns; underP; substitute)
open import FunctionBinders using (signature)
open import FunctionNormalization using (module WithBudget)
open import LocalDefinitions using (dropRaised)
open import KeyPayloadTyping using (under)
open import ScalarTree using (_↝_; _then_; along; beta) renaming (head to inHead)
open import OctetKeys using (term)
import ScalarConstructor as C
module P = C.Projection

makeOK : param C.inputs (U 0) ⊢ signature C.make ∶ U 0
makeOK = term (WithBudget.replay 6 (param C.inputs (U 0)) (U 0) (signature C.make)) refl

elimOK : C.family ⊢ C.elim ∶ U 1
elimOK = term (WithBudget.replay 8 C.family (U 1) C.elim) refl

branch : C.source ⊢ ren suc C.method ∶ Pi (var 6) (Pi (C.requires 4) (var 8))
branch = term (WithBudget.replay 6 C.source (Pi (var 6) (Pi (C.requires 4) (var 8))) (ren suc C.method)) refl

-- Keep Scalar, Make and the generated eliminator. Only the four outer inputs change.
module Install {Ω : Context} (δ : Sub) (inputs : Assigns C.inputs Ω δ) where
  self = liftS inner δ
  family = param (param Ω (U 0)) (sub self (signature C.make))
  τ = liftS inner self
  client = param family (sub τ C.elim)
  σ = liftS inner τ

  members : Assigns C.family family τ
  members = underP (signature C.make) (underP (U 0) inputs)

  placed : Assigns C.source client σ
  placed = underP C.elim members

  valid : Valid Ω → Valid client
  valid g = param✓ (param✓ (param✓ g (universe′ 0))
    (substitute (underP (U 0) inputs) makeOK)) (substitute members elimOK)

  S = var 2
  N = σ 6
  read = sub σ C.read
  required : Term → Term
  required n = App (σ 4) (App (σ 3) n)

  reader : client ⊢ read ∶ Pi S (ren suc N)
  reader = substitute placed C.typed

  head : ∀ {n} → client ⊢ n ∶ N → client ⊢ App (var 1) n ∶ Pi (required n) (var 3)
  head {n} t with apply′ (Assigns.typed placed (skipP hereP)) t
  ... | p rewrite dropRaised n (σ 4) | dropRaised n (σ 3) = p

  make : Term → Term → Term
  make n w = App (App (var 1) n) w

  -- The branch and the constructor take exactly the same two inputs.
  arm = sub σ (ren suc C.method)

  method : ∀ {n} → client ⊢ n ∶ N → client ⊢ App arm n ∶ Pi (required n) (ren suc N)
  method {n} t with apply′ (substitute placed branch) t
  ... | p rewrite dropRaised n (σ 4) | dropRaised n (σ 3)
                | under n N = p

  -- The open constructor step binds the number and witness just before the eliminator.
  fill : Term → Term → Sub
  fill n w = consSub (var 0) (consSub w (consSub n (λ i → σ (suc i))))

  -- Specialize both sides of the same equation returned by the family checker.
  equation : Term → Term → Result (Maybe (Σ Term (λ _ → Term)))
  equation n w = P.Inspect.run P.made P.arms >>= λ where
    nothing → ready nothing
    (just rhs) → ready (just (sub (fill n w) P.lhs , sub (fill n w) rhs))

  step : ∀ n w → equation n w ≡ ready (just (App read (make n w) , App (App arm n) w))
  step n w rewrite P.step = refl

  returns : ∀ n w → App (App arm n) w ↝ n
  returns n w = inHead beta then along beta (dropRaised w n)
