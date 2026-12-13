{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module FreeSequencing where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; suc)
open import EmptyAnswer using (Frame; Free; pure; issue; step; module Requests; module Terminal)
open import NaturalCoverage using (Empty; Unit; unit)
open import UniverseBounds using (asLevel; idAt)

module Execution (Op : Set → Set) (State Event Reason : Set) where
  open Terminal Reason using (Outcome; returned; halted)
  open Requests Op using (bind)

  data Reply (X : Set) : Set where
    reply : Event → State → Outcome X → Reply X

  data Trace (A : Set) : Set where
    done : State → A → Trace A
    stopped : State → Reason → Trace A
    observed : Event → Trace A → Trace A

  continue : ∀ {A B} → Trace A → (State → A → Trace B) → Trace B
  continue (done s a) f = f s a
  continue (stopped s reason) f = stopped s reason
  continue (observed e rest) f = observed e (continue rest f)

  module Run (respond : (X : Set) → Op X → State → Reply X) where
    run : ∀ {A} → State → Free Op A → Trace A
    run s (pure a) = done s a
    run s (issue f) with respond (Frame.Answer f) (Frame.operation f) s
    ... | reply e s′ (returned x) = observed e (run s′ (Frame.resume f x))
    ... | reply e s′ (halted why) = observed e (stopped s′ why)

    -- Right-hand sides use the original frame, even when it is opaque.
    -- Projecting the rebuilt frame on the left recovers its answer and request.
    run-bind : ∀ {A B} (p : Free Op A) (k : A → Free Op B) (s : State) →
               run s (bind p k) ≡ continue (run s p) (λ s′ a → run s′ (k a))
    run-bind (pure a) k s = refl
    run-bind (issue f) k s with respond (Frame.Answer f) (Frame.operation f) s
    ... | reply e s′ (returned x) rewrite run-bind (Frame.resume f x) k s′ = refl
    ... | reply e s′ (halted why) = refl

    left-unit : ∀ {A B} (a : A) (k : A → Free Op B) (s : State) →
                run s (bind (pure a) k) ≡ run s (k a)
    left-unit a k s = refl

    right-unit : ∀ {A} (p : Free Op A) (s : State) → run s (bind p pure) ≡ run s p
    right-unit (pure a) s = refl
    right-unit (issue f) s with respond (Frame.Answer f) (Frame.operation f) s
    ... | reply e s′ (returned x) rewrite right-unit (Frame.resume f x) s′ = refl
    ... | reply e s′ (halted why) = refl

    associative : ∀ {A B C} (p : Free Op A) (k : A → Free Op B) (l : B → Free Op C)
                  (s : State) →
                  run s (bind (bind p k) l) ≡ run s (bind p (λ a → bind (k a) l))
    associative (pure a) k l s = refl
    associative (issue f) k l s with respond (Frame.Answer f) (Frame.operation f) s
    ... | reply e s′ (returned x) rewrite associative (Frame.resume f x) k l s′ = refl
    ... | reply e s′ (halted why) = refl

module Counter where
  module T = Terminal Unit
  Op = T.Outcome

  module E = Execution Op Nat Nat Unit
  module R = Requests Op

  -- Each request records the old counter and increments it before answering.
  respond : (X : Set) → Op X → Nat → E.Reply X
  respond X outcome n = E.reply n (suc n) outcome
  open E.Run respond using (run)

  twiceBind : ∀ {A B} → Free Op A → (A → Free Op B) → Free Op B
  twiceBind (pure a) k = k a
  twiceBind (issue f) k =
    step (Frame.Answer f) (Frame.operation f) (λ _ →
      step (Frame.Answer f) (Frame.operation f) (λ x → twiceBind (Frame.resume f x) k))

  one : Free Op Unit
  one = R.ask Unit (T.returned unit)

  once : run 0 (R.bind one pure) ≡ E.observed 0 (E.done 1 unit)
  once = refl

  twice : run 0 (twiceBind one pure) ≡ E.observed 0 (E.observed 1 (E.done 2 unit))
  twice = refl

  different : run 0 (twiceBind one pure) ≡ run 0 one → Empty
  different ()

  no-right-unit : (∀ {A} (p : Free Op A) (s : Nat) → run s (twiceBind p pure) ≡ run s p) → Empty
  no-right-unit law = different (law one 0)

  stop : Free Op Unit
  stop = R.ask Unit (T.halted unit)

  halt-in-middle : run 0 (R.bind one (λ _ → R.bind stop (λ _ → one))) ≡
                   E.observed 0 (E.observed 1 (E.stopped 2 unit))
  halt-in-middle = refl

  module ReadLevel (A : (n : Nat) → Set (asLevel n))
                   (sample : (n : Nat) → A n)
                   (measure : (n : Nat) → A n → Nat) where
    resume : Nat → Free Op Nat
    resume n = pure (measure n (idAt n (A n) (sample n)))

    one-answer : (n : Nat) →
      run 0 (R.bind (R.ask Nat (T.returned n)) resume) ≡
      E.observed 0 (E.done 1 (measure n (sample n)))
    one-answer n = refl
