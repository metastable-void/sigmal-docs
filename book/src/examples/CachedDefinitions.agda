{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module CachedDefinitions where

open import Agda.Builtin.Bool using (true; false)
open import RawTerms true
open import RawConversion true using (U; Both; both)
open import RawEquality true using (Decide; yes; no)
open import RawTyping true using (env; nil; param; local)
open import NestedTyping using (Valid; _⊢_∶_; atLevel; convert; unique)
open import NestedReduction using (validType)
open import NestedApplications using (In; compose; reverse)
open import NestedTransport using (substitute)
open import RecordNormalForms using (compare)
open import RecordDecisions using (decide; module Rules)
open import CachedAssignments using (Checked; empty; argument; cached; transport; match; module Match)
open Match using (σ; direct; agree)

-- Earlier entries are already checked. Compare the replacement and the
-- translated body as terms, even when the declaration is a value.
module Entry {Γ Δ τ A v i} (g : Valid Γ) (d : Valid Δ) (w : Checked Δ Γ τ)
             (a : Γ ⊢ A ∶ U i) (p : Γ ⊢ v ∶ A) where
  Hit : Term → Set
  Hit x = Both (Δ ⊢ x ∶ sub τ A) (In (env Δ) (sub τ v) x)

  check : ∀ x → Decide (Hit x)
  check x with decide (Rules.checking d (atLevel i (transport g d w a)) (Rules.infer d x))
  ... | no n = no (λ { (both q _) → n q })
  ... | yes q with compare d (transport g d w p) q
  ...   | no n = no (λ { (both _ h) → n h })
  ...   | yes h = yes (both q h)

  install : ∀ {x} → Hit x → Checked Δ (local Γ A v) (consSub x τ)
  install (both q h) = cached w q h

-- A caller may keep the same request B after replacing any number of
-- transparent definitions. B has already been resolved in Δ.
module Request {Γ Δ τ t T} (g : Valid Γ) (d : Valid Δ) (w : Checked Δ Γ τ) (p : Γ ⊢ t ∶ T) where
  m = match g d w

  types : In (env Δ) (sub (σ m) T) (sub τ T)
  types with validType g p
  ... | atLevel _ a = agree m g a

  reuse : ∀ {B} → Δ ⊢ sub (σ m) t ∶ B → Δ ⊢ sub τ t ∶ B
  reuse q with validType d q
  ... | atLevel _ b = convert (transport g d w p) b
    (compose (reverse types) (unique d (substitute (direct m) p) q))

  restore : ∀ {B} → Δ ⊢ sub τ t ∶ B → Δ ⊢ sub (σ m) t ∶ B
  restore q with validType d q
  ... | atLevel _ b = convert (substitute (direct m) p) b
    (compose types (unique d (transport g d w p) q))

module Test where
  open import NestedTyping using (module Example; universe′; table′; nil✓; local✓; param✓; variable′)
  open import RawTyping true using (hereD; hereP)
  open import CompareDeclarations using (module Cases)
  open Cases using (original; swapped; wrong)
  open Example using (R; S; evidence; valid; Γ; arg)
  open RecordDecisions.Test using (accepts)

  module Row = Entry nil✓ nil✓ empty (universe′ 1) (table′ R)

  reordered : accepts (Row.check swapped) ≡ true
  reordered = refl
  wrongDirection : accepts (Row.check wrong) ≡ false
  wrongDirection = refl
  wrongUniverse : accepts (Row.check (RNil on)) ≡ false
  wrongUniverse = refl

  -- In the consumer the cached type is an alias. Its field order
  -- differs from the producer's. A second definition uses the alias.
  g = local✓ nil✓ (universe′ 1) (table′ R)
  d = local✓ nil✓ (universe′ 1) (table′ S)
  module First = Entry nil✓ d empty (universe′ 1) (table′ R)
  one = First.install {var 0} (evidence (First.check (var 0)))
  module Second = Entry g d one (universe′ 1) (variable′ hereD)
  two = Second.install {swapped} (evidence (Second.check swapped))
  g′ = local✓ g (universe′ 1) (variable′ hereD)
  module Client = Request g′ d two (variable′ hereD)

  originalResult : local nil (U 1) swapped ⊢ original ∶ U 1
  originalResult = table′ R
  reused : local nil (U 1) swapped ⊢ swapped ∶ U 1
  reused = Client.reuse originalResult
  restored : local nil (U 1) swapped ⊢ original ∶ U 1
  restored = Client.restore reused

  -- Field selection under a binder uses the cached type as its domain.
  open import NestedChecking using (module ReplayEvidence)
  open import NestedExamples using (method; extract)
  open RecordDecisions using (replay)
  open import NestedTyping using (emptyRow; literal′; complete; self)

  supplied = Row.install {swapped} (evidence (Row.check swapped))
  source = evidence (replay (local nil (U 1) original) (Pi (var 0) method) (extract (var 0)))

  projected : nil ⊢ extract swapped ∶ Pi swapped method
  projected = transport g nil✓ supplied (ReplayEvidence.Interface.resultTerm source)

  -- The next formal parameter has the type just replaced. Its image
  -- is the same caller variable for both assignments.
  module Parameter = Entry nil✓ valid empty (universe′ 1) (table′ R)
  first = Parameter.install {swapped} (evidence (Parameter.check swapped))
  withArgument = argument {A = var 0} first (variable′ hereP)
  extended = param✓ g (variable′ hereD)
  module Later = Request extended valid withArgument (variable′ hereP)

  atOriginal : Γ ⊢ var 0 ∶ original
  atOriginal = Later.reuse arg
  atSwapped : Γ ⊢ var 0 ∶ swapped
  atSwapped = Later.restore (variable′ hereP)

  -- The empty literal and an opaque parameter of the same type differ.
  E = RNil on
  value : nil ⊢ Rec on [] E end ∶ E
  value = literal′ emptyRow (table′ emptyRow) (self nil✓ (table′ emptyRow)) (λ n → n) complete
  module Value = Entry nil✓ (param✓ nil✓ (table′ {e = on} emptyRow)) empty (table′ emptyRow) value

  opaqueValue : accepts (Value.check (var 0)) ≡ false
  opaqueValue = refl
