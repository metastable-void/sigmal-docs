{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RationalExamples where

open import RationalSource

module Half = Expect (Lam (Get on 2 (var 0)) (Get on 2 (var 1)) (var 0)) (var 0) 5 1 1 2 refl refl
module TrailingZero = Expect (Lam (Get on 2 (var 0)) (Get on 2 (var 1)) (var 0)) (var 0) 50 2 1 2 refl refl
module Exponent = Expect (Lam (Get on 2 (var 0)) (Get on 2 (var 1)) (var 0)) (var 0) 5 1 1 2 refl refl
module Other = Expect (Lam (Get on 2 (var 0)) (Get on 2 (var 1)) (var 0)) (var 0) 6 1 3 5 refl refl
module Domain = ChangedFunction (Lam (Get on 0 (var 0)) (Get on 2 (var 1)) (var 0)) (var 0) 5 1 (λ ())
module Result = ChangedFunction (Lam (Get on 2 (var 0)) (Get on 1 (var 1)) (var 0)) (var 0) 5 1 (λ ())
module Body = ChangedFunction (Lam (Get on 2 (var 0)) (Get on 2 (var 1)) (var 1)) (var 0) 5 1 (λ ())
module Head = ChangedFunction (Lam (Get on 2 (var 0)) (Get on 2 (var 1)) (var 0)) (var 1) 5 1 (λ ())
module Shadow = ChangedFunction (Lam (Get on 2 (var 0)) (Get on 2 (var 0)) (var 0)) (var 0) 5 1 (λ ())
