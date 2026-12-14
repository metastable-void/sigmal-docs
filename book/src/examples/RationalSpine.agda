{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RationalSpine where

open import Agda.Builtin.Bool using (true; false)
open import FunctionTerms
open import FunctionConversion using (Empty; _≈_; step; chain; keep; _▸_; done; beta; stay)
open import FunctionTyping using (env)
open import LocalDefinitions using (In; raw; trans; reverse; expanded)
open import NeutralConversion using (decompose; argument)
open import KeyPayloadConversion using (one; four)
open import ArithmeticSteps using (flag)
open import EuclidEvaluation using (Γ; module Linked)
open import TargetEmbedding using (embed)
import PreludeRationals as L
import FunctionEmbedding as E
import RawDefinitions true as D
import RawTyping true as T

-- Two beta steps expose the natural recursor. In this fragment it is a variable.
private
  fold : Nat → Term → Term → Term → Term → Term
  fold i a b c d = App (App (App (App (var i) a) b) c) d

  blocked : ∀ j {a b c d k} → fold 5 a b c d ≈ App (var j) k → Empty
  blocked j e with decompose (four 5) (one j) e
  ... | argument () _

  afterArguments : ∀ {A B C D a b c d x y} b′ →
    In (env Γ) (App (App (Lam A B (Lam C D (fold 7 a b c d))) x) y) (flag b′) → Empty
  afterArguments {A} {B} {C} {D} {a} {b} {c} {d} {x} {y} b′ e =
    impossible b′ (trans (reverse (raw (chain first second))) e)
    where
      body = fold 7 a b c d
      first = step (keep (beta {A = A} {B = B} (stay (Lam C D body)) (stay x) ▸ stay y ▸ done))
      second = step (beta {A = C [ x ]} {B = sub (liftS inner (single x)) D}
        (stay (sub (liftS inner (single x)) body)) (stay y))
      impossible : ∀ b′ → In (env Γ) ((sub (liftS inner (single x)) body) [ y ]) (flag b′) → Empty
      impossible true eq = blocked 11 (expanded eq)
      impossible false eq = blocked 12 (expanded eq)

-- Record exchange and additional reduction fuel cannot supply a missing equation.
neitherFlag : ∀ p q b → D.In (T.env L.new) (embed (Linked.runTest p q)) (embed (flag b)) → Empty
neitherFlag p q b e = afterArguments b (E.reflectIn Γ (Linked.runTest p q) (flag b) e)
