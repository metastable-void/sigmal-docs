{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ByteSequence where

open import Agda.Builtin.Sigma using (fst)
open import FunctionTerms
open import FamilyConstructors using (mapList)
open import FunctionTyping using (_⊢_∶_)
open import ResolvedKeyConversion using (up; module Read)
import InterfaceSubstitution as I
import SequenceKeys as S
import FinEncoding as F
import OctetKeys as O
import ByteArguments as B
import ByteListTyping as T
open import OptionWire using (Byte; Fin)
open import IntegerConversions using (magnitude)
open import KeyPayloadTyping using (sequence; module Literals)
open import ClosedSymbols using (bytes)
import FiniteSums as D
import DigitCases as C

-- Keeping the substitution abstract avoids unfolding the digit operations at each head.
module Combine (δ : Sub) (z : Term)
    (folded : ∀ {n} (i : Fin n) → F.Calculation._↝_ δ z
        (F.Calculation.call δ z i) (F.Calculation.repeat δ z (magnitude i)))
    (digits : ∀ (i : Byte) → O.Gives (F.Calculation.repeat δ z (magnitude i))
                                   (fst (Literals.byte i))) where
  -- After the Fin declarations come the List site and four list bindings.
  bound = F.Calculation.numeral δ z 256
  element = App (App (δ 3) (δ 9)) bound
  encode = App (sub δ F.fold) bound
  inputs = I.images (B.values (up 1 element) (up 1 encode))
  σ = liftS inner (liftS inner (liftS inner (liftS inner inputs)))

  positions : List Byte → List Term
  positions = mapList (λ i → up 5 (F.Calculation.position δ z i))

  -- List traversal leaves one call to the encoder at each head.
  data Trace : Term → Term → Set where
    traverse : ∀ {x y} → S.Calculation._↝_ σ x y → Trace x y
    digit : ∀ {x y d t} → F.Calculation._↝_ δ z x y → O.Gives y d →
            O.placed (C.literal 8 d) ≡ t → Trace (up 5 x) (up 5 t)
    apply : ∀ {f g x y} → Trace f g → Trace x y → Trace (App f x) (App g y)
    stay : ∀ {x} → Trace x x
    follow : ∀ {x y z} → Trace x y → Trace y z → Trace x z

  contents : ∀ xs → Trace (S.Calculation.resultList σ (positions xs))
    (up 25 (sequence D.octet (Literals.byteTrees xs)))
  contents [] = stay
  contents (i ∷ is) = apply (apply stay (digit (folded i) (digits i)
    (O.sameTarget (fst (Literals.byte i))))) (contents is)

  agrees : ∀ xs → Trace (App (sub σ S.adapter) (S.Calculation.sourceList σ (positions xs)))
                        (Read.term 25 (bytes xs))
  agrees xs = follow (traverse (S.Calculation.tagged σ (positions xs))) (apply stay (contents xs))

module Proof = Combine O.σ O.zeroNat O.folded O.agrees

typed : T.Applied.dst ⊢ sub Proof.σ S.adapter ∶ sub Proof.σ S.claim
typed = T.Applied.typed
