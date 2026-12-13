{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module FunctionTerms where

open import Agda.Builtin.Bool using (false)
open import RawTerms false public hiding (Enabled; on; literal; project; slots; Rec; Get;
                                    rowEnd; rowField; RNil; RCons; Pi; Lam; App; Let)

-- Pin the constructors to this grammar even when the caller omits the type.
pattern Pi A B = node pi (A ▹ B ▹ end)
pattern Lam A B t = node lam (A ▹ B ▹ t ▹ end)
pattern App f a = node app (f ▹ a ▹ end)
pattern Let A v t = node def (A ▹ v ▹ t ▹ end)
