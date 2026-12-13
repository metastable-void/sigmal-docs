{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module LevelAgreement where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (snd)
open import RawTerms true
open import RawTyping true using (nil; env; hereD)
open import RawConversion true using (U; Empty; stop; _then_; none)
open import RawExchange true using (node′; exchange; adjacent; _∥_; unchanged; unchanged-fields)
  renaming (nil to end′)
open import DeclarationCode using (plain; record′; sort; bind; index; empty; _∷′_)
open import CheckedCodes using (module Encoding)
open import CompareDeclarations using (module Cases)
open Cases using (original; swapped)
open import NestedTyping
open Example using (R; S; evidence)
open import NestedConversion using (join; module Compare)
open import NestedApplications using (In)
open import NestedExamples using (extract; method)
open import NestedChecking using (module Run)
open import ConvertibleLevels using (assigned; sameLevel)

-- The two functions are convertible, but their annotated domains
-- put X and Y in different positions.
module First = Run.Interface 0 (evidence (Run.replay 0 nil (Pi original method) (extract original)))
module Second = Run.Interface 0 (evidence (Run.replay 0 nil (Pi swapped method) (extract swapped)))

functions : In (env nil) (extract original) (extract swapped)
functions = evidence (Compare.check nil✓ First.resultTerm Second.resultTerm 0)

domains : In (env nil) (Pi original method) (Pi swapped method)
domains = assigned nil✓ First.resultTerm Second.resultTerm functions

-- Leave the lets unreduced. The proof has to relate the local slots.
alias : Term → Term
alias T = Let (U 1) T (var 0)

aliases : In (env nil) (alias original) (alias swapped)
aliases = join stop
  (plain bind (plain sort empty ∷′ record′ (snd (Encoding.declaration In (R {nil}))) ∷′ index ∷′ empty))
  (node′ (unchanged _ ∥
    node′ (unchanged _ ∥ exchange (adjacent (λ ())) (unchanged _) (unchanged-fields _) ∥ end′)
    ∥ unchanged _ ∥ end′) then stop)
  (plain bind (plain sort empty ∷′ record′ (snd (Encoding.declaration In (S {nil}))) ∷′ index ∷′ empty))
  stop

alias-level : 1 ≡ 1
alias-level = sameLevel nil✓ (let′ (universe′ 1) (table′ R) (variable′ hereD))
  (let′ (universe′ 1) (table′ S) (variable′ hereD)) aliases

-- The same key set cannot make a level-zero row equal a level-one row.
one : Term → Term
one A = RCons on 0 A (RNil on)

different : In (env nil) (one (RNil on)) (one (U 0)) → Empty
different e with sameLevel nil✓ (table′ (column none (table′ emptyRow) emptyRow))
                                  (table′ (column none (universe′ 0) emptyRow)) e
... | ()
