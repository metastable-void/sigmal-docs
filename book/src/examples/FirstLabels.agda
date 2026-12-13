{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module FirstLabels where

open import Agda.Builtin.Bool using (Bool; true; false)
open import FunctionTerms using (Nat; zero; suc; List; []; _∷_; Term; var; App; Pi; _≡_; refl)
open import FunctionConversion using (U; Empty)
open import FunctionTyping using (Context; nil; param; _⊢_∶_; variable′; apply′; hereP; skipP)
open import FunctionNormalization using (module WithBudget; outcome; accepted)
open import FunctionBinders using (bind; result)
open import ClosedSymbols using (Input; Key; text; bytes; replay; module Compare)
open import RecordFieldComparison using (Attempt; andThen; done; invalid)
open import FamilyComparison using (module Declarations)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import SequenceLiterals using (Scalar; readScalar; module Text)
open import SymbolBootstrap using (module Public)
import FamilyConstructors as F

-- No local site can occur in these labels.
module K = Compare {Empty} (λ ())
open Declarations (Key Empty)
open Using (λ a b → K.answer (K.equal a b))

zeroCase = result (var 0)
stepCase = bind (var 0) (result (var 1))

count : Key Empty → Key Empty → Declaration
count z s = coreDecl (result (U 0)) 0 (keyed z zeroCase ∷ keyed s stepCase ∷ [])

label : Input Empty → Attempt (Key Empty)
label = replay (λ ())

Z S : Input Empty
Z = text (90 ∷ [])
S = text (83 ∷ [])

check : Input Empty → Input Empty → Attempt (F.Result Bool)
check a b = andThen (label Z) λ z → andThen (label S) λ s →
  andThen (label a) λ x → andThen (label b) λ y →
  done (compareExports 0 nil (count z s) one (var 2) (count x y) one (var 2))
  where one = App (var 0) (var 1)

reverseOrder : Attempt (F.Result Bool)
reverseOrder = andThen (label Z) λ z → andThen (label S) λ s →
  done (compareExports 0 nil (count z s) (App (var 0) (var 1)) (var 2)
    (coreDecl (result (U 0)) 0 (keyed s stepCase ∷ keyed z zeroCase ∷ []))
    (App (var 1) (var 0)) (var 2))

reordered : reverseOrder ≡ done (F.ready true)
reordered = refl

validCount : check Z S ≡ done (F.ready true)
validCount = refl

wrongRole : check S Z ≡ done (F.ready false)
wrongRole = refl

wrongTag : check Z (bytes (83 ∷ [])) ≡ done (F.ready false)
wrongTag = refl

duplicate : check Z Z ≡ done F.invalid
duplicate = refl

badScalar : check Z (text (0xD800 ∷ [])) ≡ invalid
badScalar = refl

-- In C's first field, index 3 skips the new family, S and Z to reach Count.
bootstrap : Attempt (F.Result Context)
bootstrap = andThen (label Z) λ z → andThen (label S) λ s →
  andThen (label (text (69 ∷ []))) λ e → andThen (label (text (67 ∷ []))) λ c →
  done (contextAfter 0 nil (count z s ∷
    coreDecl (result (U 0)) 0 (keyed e zeroCase ∷
      keyed c (bind (var 3) (bind (var 1) (result (var 2)))) ∷ []) ∷ []))

-- Nearest first: C, E, Sequence, S, Z, Count.
Γ = param (param (param (param (param (param nil (U 0)) (var 0))
    (Pi (var 1) (var 2))) (U 0)) (var 0)) (Pi (var 4) (Pi (var 2) (var 3)))

start : bootstrap ≡ done (F.ready Γ)
start = refl

unary : Nat → Term
unary zero = var 4
unary (suc n) = App (var 3) (unary n)

cells : List Nat → Term
cells [] = var 1
cells (n ∷ ns) = App (App (var 0) (unary n)) (cells ns)

-- Recheck the final context and the sequence for the name S.
example : outcome (WithBudget.replay 0 Γ (var 2) (cells (83 ∷ []))) ≡ accepted
example = refl

counts : ∀ n → Γ ⊢ unary n ∶ var 5
counts zero = variable′ (skipP (skipP (skipP (skipP hereP))))
counts (suc n) = apply′ (variable′ (skipP (skipP (skipP hereP)))) (counts n)

sequences : ∀ ns → Γ ⊢ cells ns ∶ var 2
sequences [] = variable′ (skipP hereP)
sequences (n ∷ ns) = apply′ (apply′ (variable′ hereP) (counts n)) (sequences ns)

-- Read the constructor forms above. Only scalar sequences can become text.
readCount : Term → Maybe Nat
readCount (var 4) = just 0
readCount (App (var 3) t) with readCount t
... | just n = just (suc n)
... | nothing = nothing
readCount _ = nothing

recoverCount : ∀ n → readCount (unary n) ≡ just n
recoverCount zero = refl
recoverCount (suc n) rewrite recoverCount n = refl

readText : Term → Maybe (List Scalar)
readText (var 1) = just []
readText (App (App (var 0) h) t) with readCount h
... | just n = Text.prepend (readScalar n) (readText t)
... | nothing = nothing
readText _ = nothing

recoverText : ∀ ns → readText (cells ns) ≡ Text.replay ns
recoverText [] = refl
recoverText (n ∷ ns) rewrite recoverCount n | recoverText ns = refl

module Agreement (Site : Set) (n t b : Site) where
  module P = Public Site n t b

  asKey : Maybe (List Scalar) → Attempt (Key Site)
  asKey nothing = invalid
  asKey (just xs) = done (P.key (P.fromText (P.wrap xs)))

  agrees : ∀ ns → asKey (readText (cells ns)) ≡
    replay {R = Empty} (λ ()) (text ns)
  agrees ns rewrite recoverText ns with Text.replay ns
  ... | nothing = refl
  ... | just _ = refl
