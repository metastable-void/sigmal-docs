{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module FixedOrderNormalization where

open import Agda.Builtin.Bool using (true)
open import RawTerms true
import RawTyping true as F
import RawDefinitions true as Fixed
import NestedTyping as N
open import NestedApplications using (reverse)
open import NestedPreservation using (include)
open import RecordNormalization using (normalization)
open import RecordAccessibility using (SN; budget)
open import RecordBudget using (Halts; replay)
open import RecordChecking using (module Run)
open import RawChecking true using (module Persistence)
open Persistence using (Settled)
open import ReplayBudget using (Eventually)

-- Only conversion changes. Translate the checked endpoint first, so
-- inclusion applies even when the other endpoint is just a raw term.
mutual
  term : ∀ {Γ t T} → N.Valid Γ → Γ F.⊢ t ∶ T → Γ N.⊢ t ∶ T
  term g (F.variable′ p) = N.variable′ p
  term g (F.universe′ i) = N.universe′ i
  term g (F.product a b) = N.product (term g a) (term (N.param✓ g (term g a)) b)
  term g (F.lambda a b t) = N.lambda (term g a) (term h b) (term h t)
    where h = N.param✓ g (term g a)
  term g (F.apply′ f x) = N.apply′ (term g f) (term g x)
  term g (F.let′ a x t) = N.let′ (term g a) (term g x) (term (N.local✓ g (term g a) (term g x)) t)
  term g (F.convert t b eq) = N.convert (term g t) (term g b) (reverse (include g (term g b) (Fixed.reverse eq)))
  term g (F.table′ {on} r) = N.table′ (row g r)
  term g (F.literal′ {on} r t eq keys es) =
    N.literal′ (row g r) (term g t) (include g (term g t) eq) keys (items g es)
  term g (F.get′ {on} r t p) = N.get′ (row g r) (term g t) p

  row : ∀ {Γ ks R i} → N.Valid Γ → F.Row on Γ ks R i → N.Row on Γ ks R i
  row g F.emptyRow = N.emptyRow
  row g (F.column n a r) = N.column n (term g a) (row (N.param✓ g (term g a)) r)

  items : ∀ {Γ js xs R} → N.Valid Γ → F.Entries on Γ js xs R → N.Entries on Γ js xs R
  items g F.complete = N.complete
  items g (F.value p t es) = N.value p (term g t) (items g es)

context : ∀ {Γ} → F.Valid Γ → N.Valid Γ
context F.nil✓ = N.nil✓
context (F.param✓ g a) = N.param✓ (context g) (term (context g) a)
context (F.local✓ g a t) = N.local✓ (context g) (term (context g) a) (term (context g) t)

strong : ∀ {Γ t T} → F.Valid Γ → Γ F.⊢ t ∶ T → SN t
strong g p = normalization (context g) (term (context g) p)

halts : Halts
halts g (F.atLevel _ p) = budget (strong g p)

finishes : ∀ Γ T t → Eventually (λ k → Settled (Run.replay k Γ T t))
finishes = replay halts
