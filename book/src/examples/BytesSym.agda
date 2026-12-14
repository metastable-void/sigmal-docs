{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module BytesSym where

open import Agda.Builtin.Sigma using (fst)
open import FunctionTerms using (List; refl)
open import OptionWire using (Byte)
open import StringKeyAdapter using (module FromList)
import StringKeyWrapper as W
import ByteListInputs as I
import ByteListTyping as T
import ByteSequence as L
import SequenceKeys as S

module Bytes = FromList (fst W.octets) W.byteSlot 25 T.Applied.dst T.valid refl L.Proof.σ T.Applied.loaded refl L.typed

module OnList (xs : List Byte) where
  xsTerm = S.Calculation.sourceList L.Proof.σ (L.Proof.positions xs)
  module Call = Bytes.Call xsTerm (I.Bytes.Public.pieces xs)
