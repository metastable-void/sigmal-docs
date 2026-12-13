{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module KeyPayloadConversion where

open import Agda.Builtin.Unit using (tt)
open import FunctionTerms
open import FunctionTyping using (env; _⊢_∶_)
open import FunctionConversion using (variableHead; applied; Empty; equal)
open import NeutralConversion using (decompose; argument; lastArgument)
open import LocalDefinitions using (In; expanded; fromExpanded; raw; reverse)
open import FunctionNormalization using (absurd)
open import FunctionChecking using (Decide)
open import FamilyConstructors using (mapList)
open import FirstLabels using (module Initial)
open import ClosedSymbols using (Key; text; bytes)
open import OptionWire using (Byte)
open import IntegerConversions using (justValue)
open import SequenceLiterals using (Scalar; module Text; module Bytes)
open import ScalarRanges using (module Points)
open import JointLevelComparison using (Either; left; right; mapDecision)
open import FiniteSums using (plus; model; module Block)
import FiniteSums as D
open import KeyPayloads using (value; asText; asBytes)
open import KeyPayloadTyping using (Γ; key; Trees; sequence; points; textKey; byteKey; module Literals)

_≈_ : Term → Term → Set
_≈_ = In (env Γ)

-- All heads here are parameters. These patterns count arguments after expansion.
pattern one i = applied (variableHead i)
pattern two i = applied (one i)
pattern three i = applied (two i)
pattern four i = applied (three i)

sameTree : ∀ a (x y : Block.Tree (model a)) → value a x ≈ value a y → x ≡ y
sameTree D.single tt tt _ = refl
sameTree (D.double a) (left x) (left y) e =
  cong left (sameTree a x y (lastArgument (one 8) (one 8) e))
sameTree (D.double a) (right x) (right y) e =
  cong right (sameTree a x y (lastArgument (one 7) (one 7) e))
sameTree (D.double a) (left x) (right y) e
  with decompose (two 8) (two 7) (expanded e)
... | argument (argument () _) _
sameTree (D.double a) (right x) (left y) e
  with decompose (two 7) (two 8) (expanded e)
... | argument (argument () _) _
sameTree (plus a b) (left x) (left y) e =
  cong left (sameTree a x y (lastArgument (two 5) (two 5) e))
sameTree (plus a b) (right x) (right y) e =
  cong right (sameTree b x y (lastArgument (two 4) (two 4) e))
sameTree (plus a b) (left x) (right y) e
  with decompose (three 5) (three 4) (expanded e)
... | argument (argument (argument () _) _) _
sameTree (plus a b) (right x) (left y) e
  with decompose (three 4) (three 5) (expanded e)
... | argument (argument (argument () _) _) _

sameList : ∀ a (xs ys : Trees a) → sequence a xs ≈ sequence a ys → xs ≡ ys
sameList a [] [] _ = refl
sameList a [] (y ∷ ys) e
  with decompose (one 2) (three 1) (expanded e)
... | argument () _
sameList a (x ∷ xs) [] e
  with decompose (three 1) (one 2) (expanded e)
... | argument () _
sameList a (x ∷ xs) (y ∷ ys) e
  with decompose (three 1) (three 1) (expanded e)
... | argument (argument _ h) t = cong₂ _∷_ (sameTree a x y (fromExpanded h))
                                           (sameList a xs ys (fromExpanded t))

open Literals using (textTrees; byteTrees; scalars; octets)
open Block using (rank)

Payload = Either (List Scalar) (List Byte)

resolved : Payload → Key Empty
resolved (left xs) = text xs
resolved (right xs) = bytes xs

term : Payload → Term
term (left xs) = asText (sequence points (textTrees xs))
term (right xs) = asBytes (sequence D.octet (byteTrees xs))

typed : ∀ p → Γ ⊢ term p ∶ key
typed (left xs) = textKey (textTrees xs)
typed (right xs) = byteKey (byteTrees xs)

sameText : ∀ xs ys → textTrees xs ≡ textTrees ys → xs ≡ ys
sameText xs ys e = justValue (sym (Text.roundTrip xs) ∙ (cong Text.replay codes ∙ Text.roundTrip ys))
  where codes = sym (scalars xs) ∙ (cong (mapList Points.code) e ∙ scalars ys)

sameBytes : ∀ xs ys → byteTrees xs ≡ byteTrees ys → xs ≡ ys
sameBytes xs ys e = justValue (sym (Bytes.roundTrip xs) ∙ (cong Bytes.replay codes ∙ Bytes.roundTrip ys))
  where codes = sym (octets xs) ∙ (cong (mapList (rank (model D.octet))) e ∙ octets ys)

-- Match the tags before expanding the two encoded lists.
different : ∀ {x y} → asText x ≈ asBytes y → Empty
different eq with decompose (four 15) (four 13) (expanded eq)
... | argument (argument (argument (argument () _) _) _) _

reflect : ∀ p q → term p ≈ term q → resolved p ≡ resolved q
reflect (left xs) (left ys) e = cong text (sameText xs ys
  (sameList points (textTrees xs) (textTrees ys) (lastArgument (three 15) (three 15) e)))
reflect (right xs) (right ys) e = cong bytes (sameBytes xs ys
  (sameList D.octet (byteTrees xs) (byteTrees ys) (lastArgument (three 13) (three 13) e)))
reflect (left xs) (right ys) e = absurd (different e)
reflect (right xs) (left ys) e = absurd (different (reverse e))

preserve : ∀ p q → resolved p ≡ resolved q → term p ≈ term q
preserve (left xs) (left .xs) refl = raw equal
preserve (right xs) (right .xs) refl = raw equal

compare : ∀ p q → Decide (term p ≈ term q)
compare p q = mapDecision (preserve p q) (reflect p q) (Initial.K.equal (resolved p) (resolved q))

module Cases where
  open import Agda.Builtin.Bool using (true; false)
  open import SequenceLiterals using (scalar; yes)
  open import KeyPayloads using (point; maximum) renaming (one to singleton)

  top : term (left (scalar 0x10FFFF yes ∷ [])) ≡ asText (singleton point maximum)
  top = refl

  matches : Initial.K.answer (compare (left []) (left [])) ≡ true
  matches = refl

  tags : Initial.K.answer (compare (left []) (right [])) ≡ false
  tags = refl

  exact : Initial.K.answer (compare (left (scalar 0xE9 yes ∷ []))
                                    (left (scalar 0x65 yes ∷ scalar 0x301 yes ∷ []))) ≡ false
  exact = refl
