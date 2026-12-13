{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module FunctionConversion where

open import Agda.Builtin.Bool using (false)
open import RawConversion false public hiding (U; Absent; none; miss; Select; first; skip; pick; agrees; pickWalk; pickStep; projectβ; contractGet)
open import FunctionTerms using (node; universe; end)
pattern U i = node (universe i) end
