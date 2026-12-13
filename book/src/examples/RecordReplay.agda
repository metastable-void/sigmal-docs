{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordReplay where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (_,_)
open import RawTerms true
open import RawConversion true using (U)
open import RawTyping true using (Context; nil; param; local)
open import RawChecking true using (Judgment; yes; no; incomplete; Typed)
open import RecordChecking using (module Run)
open import RecordConversion using (Limit)
open import RecordTyping using ()
open RecordTyping.Example using (Γ; valid; R; keys; xs; r; idA; readItem)

data Verdict : Set where accepted rejected pending : Verdict

outcome : ∀ {P} → Judgment Limit P → Verdict
outcome (yes _) = accepted
outcome (no _) = rejected
outcome (incomplete _) = pending

replay : Nat → Context → Term → Term → Verdict
replay b Δ T t = outcome (Run.replay b Δ T t)

-- Infer the declaration, the reversed literal and the dependent application.
plain = Rec on keys R xs

data Inferred : Set where
  returns : Term → Inferred
  failed unfinished : Inferred

readType : ∀ {Δ t} → Judgment Limit (Typed Δ t) → Inferred
readType (yes (T , _)) = returns T
readType (no _) = failed
readType (incomplete _) = unfinished

projection : readType (Run.infer 0 valid (Get on 30 plain)) ≡ returns (Get on 10 plain)
projection = refl

empty-row : replay 0 nil (RNil on) (Rec on [] (RNil on) end) ≡ accepted
empty-row = refl
universe-too-low : replay 0 Γ (U 0) R ≡ rejected
universe-too-low = refl
reversed : replay 0 Γ R plain ≡ accepted
reversed = refl
under-let : replay 1 Γ R r ≡ accepted
under-let = refl
call = App readItem r
one-left : replay 1 Γ (var 1) call ≡ pending
one-left = refl
two-enough : replay 2 Γ (var 1) call ≡ accepted
two-enough = refl
wrong-claim : replay 2 Γ (U 0) call ≡ rejected
wrong-claim = refl

-- A malformed environment, annotation, declaration or initializer cannot
-- be hidden by a projection that discards it.
invalid-context : replay 1 (local Γ R (var 0)) (U 1) R ≡ rejected
invalid-context = refl
non-record : replay 0 Γ (U 0) (Rec on [] (U 0) end) ≡ rejected
non-record = refl
duplicate-column : replay 0 Γ (U 1) (RCons on 1 (U 0) (RCons on 1 (var 0) (RNil on))) ≡ rejected
duplicate-column = refl
bad-tail : replay 0 Γ (U 1) (RCons on 1 (U 0) (var 0)) ≡ rejected
bad-tail = refl
bad-method = Rec on keys R (var 0 ▹ var 0 ▹ var 1 ▹ end)
ignored-field : replay 1 Γ (var 1) (Get on 30 bad-method) ≡ rejected
ignored-field = refl
nested : replay 0 Γ (RCons on 1 R (RNil on))
         (Rec on (1 ∷ []) (RCons on 1 R (RNil on)) (plain ▹ end)) ≡ accepted
nested = refl
wrong-item : replay 0 Γ R (Rec on keys R (var 1 ▹ idA ▹ var 1 ▹ end)) ≡ rejected
wrong-item = refl

-- A complete layout reaches a comparison that needs one contraction.
one = RCons on 8 (Let (U 0) (var 1) (var 0)) (RNil on)
good = Rec on (8 ∷ []) one (var 0 ▹ end)
limited : replay 0 Γ one good ≡ pending
limited = refl
enough : replay 1 Γ one good ≡ accepted
enough = refl
duplicate : replay 0 Γ one (Rec on (8 ∷ 8 ∷ []) one (var 0 ▹ var 9 ▹ end)) ≡ rejected
duplicate = refl
missing : replay 0 Γ one (Rec on [] one end) ≡ rejected
missing = refl
extra : replay 0 Γ one (Rec on (8 ∷ 9 ∷ []) one (var 0 ▹ var 0 ▹ end)) ≡ rejected
extra = refl

-- The annotation can compute a declaration absent from the literal syntax.
computed = App (Lam (U 0) (U 0) (RCons on 8 (var 0) (RNil on))) (var 1)
computed-row : replay 1 Γ computed (Rec on (8 ∷ []) computed (var 0 ▹ end)) ≡ accepted
computed-row = refl

-- P : R → U 0, p : P plain. Both claims below are well formed.
in-order = Rec on (10 ∷ 20 ∷ 30 ∷ []) R (var 1 ▹ idA ▹ var 0 ▹ end)
constant-x = Lam (var 1) (var 2) (var 1)
changed = Rec on keys R (var 0 ▹ constant-x ▹ var 1 ▹ end)
Δ = param (param Γ (Pi R (U 0))) (App (var 0) (ren suc plain))
claim : Term → Term
claim t = App (var 1) (ren suc (ren suc t))
exchange : replay 0 Δ (claim in-order) (var 0) ≡ accepted
exchange = refl
different-value : replay 0 Δ (claim changed) (var 0) ≡ rejected
different-value = refl
