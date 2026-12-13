{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module NeutralConversion where

open import FunctionTerms
open import FunctionConversion
open import LocalDefinitions using (expand; In; expanded; fromExpanded; mapConversion)

-- The spine is the head followed by its arguments in application order.
data SameSpine : Term → Term → Set where
  bound : ∀ i → SameSpine (var i) (var i)
  declared : ∀ c → SameSpine (node (constant c) end) (node (constant c) end)
  argument : ∀ {f g a b} → SameSpine f g → a ≈ b → SameSpine (App f a) (App g b)

identical : ∀ {t} → Neutral t → SameSpine t t
identical (variableHead i) = bound i
identical (opaqueHead c) = declared c
identical (applied f) = argument (identical f) equal

reverseSpine : ∀ {t u} → SameSpine t u → SameSpine u t
reverseSpine (bound i) = bound i
reverseSpine (declared c) = declared c
reverseSpine (argument p q) = argument (reverseSpine p) (back q)

compose : ∀ {t u v} → SameSpine t u → SameSpine u v → SameSpine t v
compose (bound i) (bound .i) = bound i
compose (declared c) (declared .c) = declared c
compose (argument f a) (argument g b) = argument (compose f g) (chain a b)

-- A parallel step can reduce arguments but cannot contract a neutral head.
alongStep : ∀ {t u} → Neutral t → t ⇒ u → SameSpine t u
alongStep (variableHead i) atom = bound i
alongStep (opaqueHead c) (keep done) = declared c
alongStep (applied f) (keep (p ▸ q ▸ done)) = argument (alongStep f p) (step q)
alongStep (applied ()) (beta p q)

alongPath : ∀ {t u} → Neutral t → Steps t u → SameSpine t u
alongPath h stop = identical h
alongPath h (p then ps) = compose (alongStep h p) (alongPath (neutralStep h p) ps)

decompose : ∀ {t u} → Neutral t → Neutral u → t ≈ u → SameSpine t u
decompose t u conv with commonReduct conv
... | meet _ p q = compose (alongPath t p) (reverseSpine (alongPath u q))

rebuild : ∀ {t u} → SameSpine t u → t ≈ u
rebuild (bound i) = equal
rebuild (declared c) = equal
rebuild (argument {g = g} {a} p q) = chain
  (mapConversion (λ f → App f a) (λ s → keep (s ▸ stay a ▸ done)) (rebuild p))
  (mapConversion (App g) (λ s → keep (stay g ▸ s ▸ done)) q)

-- Check rigidity after expanding local definitions on each side.
lastArgument : ∀ {Γ f g a b} → Neutral (sub (expand Γ) f) → Neutral (sub (expand Γ) g) →
               In Γ (App f a) (App g b) → In Γ a b
lastArgument f g conv with decompose (applied f) (applied g) (expanded conv)
... | argument _ q = fromExpanded q

-- In λ P w. w, P is the next-to-last binder. The comparison is under both binders.
module FreshFamily where
  open import LocalDefinitions using (assume; supply; substIn; dropRaised; pastVar; unfold; renameIn; raw)
  open import FunctionTyping using (appEq)

  weaken : ∀ {Γ a b} → In Γ a b → In (assume Γ) (ren suc a) (ren suc b)
  weaken = renameIn suc (λ body → unfold (pastVar body))

  lower : ∀ {Γ a b} → In (assume Γ) (ren suc a) (ren suc b) → In Γ a b
  lower {a = a} {b} eq with substIn (single (U 0)) (supply (U 0)) eq
  ... | p rewrite dropRaised (U 0) a | dropRaised (U 0) b = p

  atP : Term → Term
  atP e = App (var 1) (ren suc (ren suc e))

  enough : ∀ {Γ e k} → In Γ e k → In (assume (assume Γ)) (atP e) (atP k)
  enough p = appEq (raw equal) (weaken (weaken p))

  needed : ∀ {Γ e k} → In (assume (assume Γ)) (atP e) (atP k) → In Γ e k
  needed {e = e} {k} p = lower {a = e} {k} (lower {a = ren suc e} {ren suc k}
    (lastArgument (variableHead 1) (variableHead 1) p))

module Example where
  open import FunctionTyping using (nil; param; local)
  open import FunctionNormalization using (module WithBudget; outcome; accepted; rejected)

  -- Both inputs to F inhabit U 1. A local variable holds a value of F small.
  small = U 0
  arrow = Pi small small
  kind = Pi (U 1) (U 1)
  generic = param (param nil kind) (App (var 0) small)

  distinct-inputs : small ≈ arrow → Empty
  distinct-inputs p = productIsNotUniverse (back p)

  different-at-a-parameter :
    outcome (WithBudget.replay 1 generic (App (var 1) arrow) (var 0)) ≡ rejected
  different-at-a-parameter = refl

  alias = local generic kind (var 1)
  same-through-alias : outcome (WithBudget.replay 2 alias (App (var 0) small) (var 1)) ≡ accepted
  same-through-alias = refl

  different-through-alias : outcome (WithBudget.replay 2 alias (App (var 0) arrow) (var 1)) ≡ rejected
  different-through-alias = refl

  -- Specialize F to the checked constant function returning U 0.
  fixed = Lam (U 1) (U 1) small
  fixed-checks : outcome (WithBudget.replay 1 nil kind fixed) ≡ accepted
  fixed-checks = refl

  same-after-specialization : outcome (WithBudget.replay 1
    (param nil (App fixed small)) (App fixed arrow) (var 0)) ≡ accepted
  same-after-specialization = refl

-- A program cannot extract equality of inputs from equality of outputs
-- for an arbitrary function supplied by its caller.
module IdentityEvidence where
  open import Agda.Builtin.Bool using (Bool; false; true)

  no-general-inverse :
    ((f : Bool → Bool) (x y : Bool) → f x ≡ f y → x ≡ y) → Empty
  no-general-inverse inverse with inverse (λ _ → false) false true refl
  ... | ()
