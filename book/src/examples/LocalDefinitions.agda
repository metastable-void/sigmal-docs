{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module LocalDefinitions where

open import Agda.Builtin.Bool using (false)
open import RawDefinitions false public hiding (FromCons; parts; consSteps; splitRow)
