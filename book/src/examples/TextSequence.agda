{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module TextSequence where

open import Agda.Builtin.Maybe using (just)
open import Agda.Builtin.Sigma using (_,_)
open import FunctionTerms
open import FunctionConversion using (Both)
open import FunctionTyping using (_⊢_∶_; variable′; skipP; hereP)
open import FamilyConstructors using (ready; mapList)
open import ScalarInstall using (Γ; N; _⇒_)
open import ByteArguments using (before)
open import ScalarValidity using (flag; yes; module Unicode)
open import NumericKeys using (numeral)
open import SequenceLiterals using (Scalar) renaming (number to code)
open import ScalarRanges using (module Points)
open import KeyPayloadTyping using (points; key; sequence; module Literals)
open import ResolvedKeyConversion using (up; module Read)
open import ClosedSymbols using (text)
open import ScalarApplication using (module For)
open import ScalarPayload using (module Connect)
import ScalarTree as T
import ScalarTyping
import ScalarWitness as W
import TextList
import SequenceKeys as S
import ByteListInputs as L

module Combine (test : Term) (ok : Γ ⊢ test ∶ N ⇒ flag)
  (accept : ∀ s → Both (W.TypeReplay (W.H (App test (numeral (code s)))) (W.H yes))
                     (W.Δ ⊢ var 0 ∶ W.H yes))
  (convert : Term) (checks : Γ ⊢ convert ∶ N ⇒ T.type points)
  (computes : ∀ s → App convert (numeral (code s)) T.↝ T.literal points (Points.encode s)) where
  module A = For test ok accept
  module P = Connect test ok accept convert checks computes
  module D = TextList.Use A.I.client A.valid refl A.I.S P.encode (variable′ (skipP (skipP hereP))) P.typed
  open D using (σ; dst; adapter; list)

  -- The list site and the four generated list bindings follow Scalar.
  elements : List Scalar → List Term
  elements = mapList (λ s → up 5 (A.literal s))
  source = λ xs → S.Calculation.sourceList σ (elements xs)

  prefix : before 5 dst ≡ just A.I.client
  prefix = refl

  -- Only the finished scalar crosses the five bindings. Its conversion
  -- evidence stays in the original scope. Check Cons with both arguments.
  data Input : Term → Term → Set where
    empty : dst ⊢ sub σ L.empty ∶ list → Input (sub σ L.empty) list
    cons : ∀ {h t} → dst ⊢ sub σ L.put ∶ Pi (up 5 A.I.S) (Pi (up 1 list) (up 2 list)) →
           A.Evidence h A.I.S → Input t list → Input (App (App (sub σ L.put) (up 5 h)) t) list
    call : ∀ {x} → dst ⊢ adapter ∶ list ⇒ up 24 key → Input x list →
           Input (App adapter x) (up 24 key)

  pieces : ∀ xs → Input (source xs) list
  pieces [] = empty D.empty
  pieces (s ∷ ss) = cons D.prepend (A.build s) (pieces ss)

  application : ∀ xs → Input (App adapter (source xs)) (up 24 key)
  application xs = call D.typed (pieces xs)

  data Trace : Term → Term → Set where
    traverse : ∀ {x y} → S.Calculation._↝_ σ x y → Trace x y
    tree : ∀ {x y} → x T.↝ y → Trace (up 5 x) (up 5 y)
    scalar : ∀ s {x y} → A.I.equation (A.num (code s)) A.proof ≡ ready (just (x , y)) →
             Trace (up 5 x) (up 5 y)
    apply : ∀ {f g x y} → Trace f g → Trace x y → Trace (App f x) (App g y)
    stay : ∀ {x} → Trace x x
    follow : ∀ {x y z} → Trace x y → Trace y z → Trace x z

  element : ∀ s → Trace (App (σ 8) (up 5 (A.literal s))) (up 5 (P.target s))
  element s = follow (tree (P.start (A.literal s)))
    (follow (apply stay (scalar s (P.middle s))) (tree (P.finish s)))

  contents : ∀ xs → Trace (S.Calculation.resultList σ (elements xs))
    (up 24 (sequence points (Literals.textTrees xs)))
  contents [] = stay
  contents (s ∷ ss) = apply (apply stay (element s)) (contents ss)

  agrees : ∀ xs → Trace (App adapter (source xs)) (Read.term 24 (text xs))
  agrees xs = follow (traverse (S.Calculation.tagged σ (elements xs))) (apply stay (contents xs))

module Proof = Combine Unicode.test Unicode.typed W.accept T.convert ScalarTyping.converter T.correct
