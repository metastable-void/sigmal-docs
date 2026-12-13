{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module NestedExchange where

open import Agda.Builtin.Bool using (true)
open import RawTerms true
open import RawConversion true using (stop; _then_)
open import RawTyping true using (env)
open import RawPreservation true using (module Swapping)
open import RawExchange true using
  (Across; Pairs; leaf; node′; exchange; _∥_; chosen; instantiate; unchanged; Permutes; swaps; absent)
  renaming (nil to end′)
import RawDefinitions true as Fixed
open import NestedTyping
open import NestedApplications using (In; compose; reverse)
open import NestedTransport using (argument; subRow)
open import NestedPreservation using (include; retarget; restore; receiver; module Param; module Local)
open Swapping In

order : ∀ {E t u} → Across t u → Fixed.In E t u
order p = Fixed.direct (swaps p)

equated : ∀ {Γ t u T} → Valid Γ → Γ ⊢ t ∶ T → Across t u → In (env Γ) t u
equated g t p = include g t (order p)

-- Check each changed child at its old type. In a literal this leaves
-- the outer swap until all inner exchanges have been accounted for.
mutual
  preserve : ∀ {Γ t u T} → Valid Γ → Γ ⊢ t ∶ T → Across t u → Γ ⊢ u ∶ T
  preserve g (convert t b h) p = convert (preserve g t p) b h
  preserve g (variable′ p) leaf = variable′ p
  preserve g (universe′ i) (node′ end′) = universe′ i
  preserve g (product a b) (node′ (_∥_ {u = C} p (q ∥ end′))) =
    product (preserve g a p) (Param.term {C = C} a (equated g a p) (preserve (param✓ g a) b q))
  preserve g l@(lambda a b t) (node′ (_∥_ {u = C} p (q ∥ r ∥ end′))) =
    restore g l (lambda (preserve g a p) (change b′) (change body′)) (order (node′ (p ∥ q ∥ end′)))
    where
      open Param {C = C} a (equated g a p) renaming (term to change)
      b′ = preserve (param✓ g a) b q
      body′ = convert (preserve (param✓ g a) t r) b′ (equated (param✓ g a) b q)
  preserve g t@(apply′ {B = B} f a) (node′ (p ∥ q ∥ end′)) =
    restore g t (apply′ (preserve g f p) (preserve g a q)) (order (instantiate (unchanged B) q))
  preserve g l@(let′ {B = B} a x t) (node′ (_∥_ {u = C} p (q ∥ r ∥ end′))) =
    restore g l (let′ a′ (convert (preserve g x q) a′ h)
      (Local.term {C = C} a h (order q) (preserve (local✓ g a x) t r))) (order (instantiate (unchanged B) q))
    where
      a′ = preserve g a p
      h = equated g a p
  preserve g (table′ {on} h) p = table′ (preserveRow g h p)
  preserve g (literal′ {on} h t eq c es) (node′ (p ∥ ps)) =
    convert (literal′ h (preserve g t p) (compose back′ eq) c (entries g h es ps)) t back′
    where back′ = reverse (equated g t p)
  preserve g (literal′ {on} h t eq c es) (exchange s p ps) =
    convert (literal′ h (preserve g t p) (compose back′ eq)
      (λ n → absent s (c n)) (exchangeEntries s (entries g h es ps))) t back′
    where back′ = reverse (equated g t p)
  preserve g (get′ {on} h r f) (node′ (p ∥ end′)) = receiver g h r (preserve g r p) f (order p)

  preserveRow : ∀ {Γ ks R S i} → Valid Γ → Row on Γ ks R i → Across R S → Row on Γ ks S i
  preserveRow g emptyRow (node′ end′) = emptyRow
  preserveRow g (column n a b) (node′ (_∥_ {u = C} p (q ∥ end′))) =
    column n (preserve g a p) (Param.row {C = C} a (equated g a p) (preserveRow (param✓ g a) b q))

  entries : ∀ {Γ js xs ys ks R i} → Valid Γ → Row on Γ ks R i → Entries on Γ js xs R →
            Pairs xs ys → Entries on Γ js ys R
  entries g emptyRow complete _ = complete
  entries g (column _ a b) (value {B = B} p x rest) ps =
    value p y (retarget g (entries g (subRow (argument g x) b) rest ps)
                  (subRow (argument g y) b) (order (instantiate (unchanged B) (chosen p ps))))
    where y = preserve g x (chosen p ps)

exchangeTyped : ∀ {Γ t u T} → Valid Γ → Γ ⊢ t ∶ T → Permutes t u → Γ ⊢ u ∶ T
exchangeTyped g t stop = t
exchangeTyped g t (p then ps) = exchangeTyped g (preserve g t p) ps

module Test where
  open import RawExchange true using (adjacent; renamed; invert)
  open import NestedChecking using (module Run)
  open import NestedExamples using (Δ; method; extract; reordered; box)
  open import NestedReplay using (crossed; packed; package)
  open import CompareDeclarations using (module Cases)
  open Cases using (original; swapped)
  open NestedTyping.Example using (evidence)

  -- The function expects X before Y. Its argument declares Y first.
  new = Rec on (1 ∷ 2 ∷ 0 ∷ []) swapped (var 1 ▹ var 0 ▹ var 2 ▹ end)
  move : Across reordered new
  move = exchange (adjacent (λ ())) (unchanged swapped) (leaf ∥ leaf ∥ leaf ∥ end′)

  call = App (extract original) new
  result = method [ reordered ]
  path : Permutes crossed call
  path = node′ (unchanged (extract original) ∥ move ∥ end′) then stop

  originalCall = evidence (Run.replay 2 Δ result crossed)
  open Run.Interface 2 originalCall
  moved : Δ ⊢ call ∶ result
  moved = exchangeTyped contextOK resultTerm path
  restored : Δ ⊢ crossed ∶ result
  restored = exchangeTyped contextOK moved (invert path)

  -- Exchange the argument inside a local definition, keeping its
  -- original projections in the claimed result type.
  use = App (extract original) (var 0)
  localCall = evidence (Run.replay 2 Δ result (Let swapped reordered use))
  module LocalCall = Run.Interface 2 localCall
  under-let : Δ ⊢ Let swapped new use ∶ result
  under-let = preserve contextOK LocalCall.resultTerm
    (node′ (unchanged swapped ∥ move ∥ unchanged use ∥ end′))

  -- The outer item depends on the package. Both literal orders change.
  updated = Rec on (5 ∷ 6 ∷ []) (box original) (ren suc new ▹ var 0 ▹ end)
  packing = evidence (Run.replay 1 package (box swapped) packed)
  module Packing = Run.Interface 1 packing
  nested : package ⊢ updated ∶ box swapped
  nested = preserve Packing.contextOK Packing.resultTerm
    (exchange (adjacent (λ ())) (unchanged (box original)) (leaf ∥ renamed suc move ∥ end′))
