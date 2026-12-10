{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module LocalSiteReplay where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)

-- The producer has already identified its introduction sites.
-- A leaf denotes the brand of a type with the fixture's fixed payload.
data Value (K : Set) : Set where
  brand : K → Value K
  pair : Value K → Value K → Value K

data Var : Nat → Set where
  newest : ∀ {n} → Var (suc n)
  older : ∀ {n} → Var n → Var (suc n)

data Term (R : Set) (n : Nat) : Set where
  site : R → Term R n
  var : Var n → Term R n
  both : Term R n → Term R n → Term R n
  bind : Term R n → Term R (suc n) → Term R n

extend : ∀ {K n} → Value K → (Var n → Value K) → Var (suc n) → Value K
extend v env newest = v
extend v env (older i) = env i

eval : ∀ {R K n} → (R → K) → (Var n → Value K) → Term R n → Value K
eval resolve env (site r) = brand (resolve r)
eval resolve env (var i) = env i
eval resolve env (both l r) = pair (eval resolve env l) (eval resolve env r)
eval resolve env (bind rhs body) = eval resolve (extend (eval resolve env rhs) env) body

relabel : ∀ {R S n} → (R → S) → Term R n → Term S n
relabel f (site r) = site (f r)
relabel f (var i) = var i
relabel f (both l r) = both (relabel f l) (relabel f r)
relabel f (bind rhs body) = bind (relabel f rhs) (relabel f body)

module Replay {R S K : Set} (source : R → K) (loaded : S → K) (move : R → S)
              (at-site : ∀ r → loaded (move r) ≡ source r) where

  agrees : ∀ {n} (e : Term R n) (env : Var n → Value K) →
           eval loaded env (relabel move e) ≡ eval source env e
  agrees (site r) env rewrite at-site r = refl
  agrees (var i) env = refl
  agrees (both l r) env rewrite agrees l env | agrees r env = refl
  agrees (bind rhs body) env rewrite agrees rhs env =
    agrees body (extend (eval source env rhs) env)

data Anchor : Set where
  shared first second : Anchor

data Slot : Set where
  s0 s1 s2 : Slot

-- These are private slot numbers chosen by one checked-interface producer.
encode : Anchor → Slot
encode shared = s2
encode first = s1
encode second = s0

decode : Slot → Anchor
decode s0 = second
decode s1 = first
decode s2 = shared

roundtrip : ∀ k → decode (encode k) ≡ k
roundtrip shared = refl
roundtrip first = refl
roundtrip second = refl

exports : Term Anchor zero
exports = both (bind (site shared) (both (var newest) (var newest)))
               (both (site first) (site second))

empty : ∀ {K} → Var zero → Value K
empty ()

same-exports : eval decode empty (relabel encode exports) ≡ eval (λ k → k) empty exports
same-exports = Replay.agrees (λ k → k) decode encode roundtrip exports empty

exchange : Anchor → Anchor
exchange shared = shared
exchange first = second
exchange second = first

undo : ∀ k → exchange (exchange k) ≡ k
undo shared = refl
undo first = refl
undo second = refl

reflects-equality : ∀ {a b} → exchange a ≡ exchange b → a ≡ b
reflects-equality {a} {b} eq with exchange a | exchange b | eq | undo a | undo b
... | x | .x | refl | refl | refl = refl

swapped : Slot → Anchor
swapped s = exchange (decode s)

data Void : Set where

swap-changes-exports : eval swapped empty (relabel encode exports) ≡
                       eval (λ k → k) empty exports → Void
swap-changes-exports ()

-- After substituting the argument in the shared pair, erasing site references
-- gives the same syntax as two independent introductions.
data Mark : Set where
  anonymous : Mark

copied distinct : Term Anchor zero
copied = both (site shared) (site shared)
distinct = both (site first) (site second)

shared-after-substitution : eval (λ k → k) empty copied ≡
  eval (λ k → k) empty (bind (site shared) (both (var newest) (var newest)))
shared-after-substitution = refl

forget : Term Anchor zero → Term Mark zero
forget = relabel (λ _ → anonymous)

same-unmarked-syntax : forget copied ≡ forget distinct
same-unmarked-syntax = refl

cannot-recover-both : (recover : Term Mark zero → Value Anchor) →
  recover (forget copied) ≡ eval (λ k → k) empty copied →
  recover (forget distinct) ≡ eval (λ k → k) empty distinct → Void
cannot-recover-both recover p q with recover (forget copied) | p | q
... | .(pair (brand shared) (brand shared)) | refl | ()
