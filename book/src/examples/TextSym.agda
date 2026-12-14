{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module TextSym where

open import FunctionTerms
open import FunctionTyping using (_⊢_∶_)
open import KeyPayloadTyping using (key)
open import ResolvedKeyConversion using (up; module Read)
open import ClosedSymbols using (text)
open import Agda.Builtin.Sigma using (fst)
open import SequenceLiterals using (Scalar)
open import StringKeyAdapter using (module FromList)
open import TextSequence using (module Proof)
import StringKeyWrapper as W
import TextList as L

module D = L.Checked
module Text = FromList (fst W.scalars) W.textSlot 24 D.dst D.valid refl D.σ D.loaded refl D.ListAdapter.typed
  using (checked; module Reduce; module Call)

-- An empty list needs no witness conversion, so the record checker handles the whole call.
module Empty = Text.Call (Proof.source []) D.empty using (start; selected)

-- For a literal list, the conversion evidence stays in the scalar context.
module OnList (xs : List Scalar) where
  xsTerm = Proof.source xs
  input : Proof.Input xsTerm D.list
  input = Proof.pieces xs
  module Call = Text.Reduce xsTerm using (match; result; read; finish; resume)
  application : Proof.Input (App D.adapter xsTerm) (up 24 key)
  application = Proof.application xs
  result : Proof.Trace (App D.adapter xsTerm) (Read.term 24 (text xs))
  result = Proof.agrees xs
  reader : D.dst ⊢ Read.term 24 (text xs) ∶ up 24 key
  reader = D.reader xs
