{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ServerExecution where

open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤; tt)
open import ErrorContinuation using (Result; ok; err)
open import FunctionTerms using (cong)
open import FunctionConversion using (Empty)
open import WellFounded using (_≤_; reflexive)

module Protocol (Connection Error : Set) where
  Response = Result ⊤ Error

  -- Tickets distinguish successive accepts within this one execution.
  data State : Set where
    ready accepting : Nat → State
    running : Nat → Connection → State
    closing : Nat → Connection → Response → State
    failed : Error → State
    aborted : State

  data InFlight : State → Set where
    acceptPending : ∀ {i} → InFlight (accepting i)
    callbackActive : ∀ {i c} → InFlight (running i c)
    closePending : ∀ {i c r} → InFlight (closing i c r)

  data Live : State → Set where
    beforeAccept : ∀ {i} → Live (ready i)
    waiting : ∀ {s} → InFlight s → Live s

  data Event : State → Set where
    start : ∀ {i} → Event (ready i)
    delivered : ∀ i → Connection → Event (accepting i)
    returned : ∀ {i c} → Response → Event (running i c)
    closeAck : ∀ i {c r} → Event (closing i c r)
    poll : ∀ {s} → InFlight s → Event s
    abort : ∀ {s} → Live s → Event s

  advance : ∀ {s} → Event s → State
  advance (start {i}) = accepting i
  advance (delivered i c) = running i c
  advance (returned {i} {c} r) = closing i c r
  advance (closeAck i {r = ok tt}) = ready (suc i)
  advance (closeAck i {r = err e}) = failed e
  advance {s} (poll _) = s
  advance (abort _) = aborted

  data Action : Set where
    accept : Nat → Action
    handle close : Nat → Connection → Action

  data Run (s : State) : State → Set where
    end : Run s s
    _then_ : ∀ {t} (e : Event s) → Run (advance e) t → Run s t

  infixr 4 _then_

  -- Observations record submissions. Polling or receiving an acknowledgement
  -- adds no second submission to the trace.
  trace : ∀ {s t} → Run s t → List Action
  trace end = []
  trace (start {i} then rest) = accept i ∷ trace rest
  trace (delivered i c then rest) = handle i c ∷ trace rest
  trace (returned {i} {c} _ then rest) = close i c ∷ trace rest
  trace (closeAck _ then rest) = trace rest
  trace (poll _ then rest) = trace rest
  trace (abort _ then rest) = trace rest

  noEventAfterFailure : ∀ {e} → Event (failed e) → Empty
  noEventAfterFailure (poll ())
  noEventAfterFailure (abort (waiting ()))

  noEventAfterAbort : Event aborted → Empty
  noEventAfterAbort (poll ())
  noEventAfterAbort (abort (waiting ()))

  absurd : ∀ {A : Set} → Empty → A
  absurd ()

  terminalTrace : ∀ {s t} → (Event s → Empty) → (r : Run s t) → trace r ≡ []
  terminalTrace impossible end = refl
  terminalTrace impossible (e then rest) = absurd (impossible e)

  -- Three consecutive positions per ticket: accept, callback, close.
  base : Nat → Nat
  base zero = zero
  base (suc i) = suc (suc (suc (base i)))

  position : Action → Nat
  position (accept i) = base i
  position (handle i c) = suc (base i)
  position (close i c) = suc (suc (base i))

  earliest : State → Nat
  earliest (ready i) = base i
  earliest (accepting i) = suc (base i)
  earliest (running i c) = suc (suc (base i))
  earliest (closing i c r) = base (suc i)
  earliest (failed e) = 0
  earliest aborted = 0

  data Ordered (lower : Nat) : List Action → Set where
    empty : Ordered lower []
    issue : ∀ {a rest} → lower ≤ position a → Ordered (suc (position a)) rest → Ordered lower (a ∷ rest)

  ordered : ∀ {s t} (r : Run s t) → Ordered (earliest s) (trace r)
  ordered end = empty
  ordered (start then rest) = issue (reflexive _) (ordered rest)
  ordered (delivered i c then rest) = issue (reflexive _) (ordered rest)
  ordered (returned r then rest) = issue (reflexive _) (ordered rest)
  ordered (closeAck i {r = ok tt} then rest) = ordered rest
  ordered (closeAck i {r = err e} then rest) rewrite terminalTrace noEventAfterFailure rest = empty
  ordered (poll _ then rest) = ordered rest
  ordered (abort _ then rest) rewrite terminalTrace noEventAfterAbort rest = empty

  polls : ∀ {s t} → Nat → InFlight s → Run s t → Run s t
  polls zero p rest = rest
  polls (suc n) p rest = poll p then polls n p rest

  pollsSilent : ∀ {s t} n (p : InFlight s) (rest : Run s t) → trace (polls n p rest) ≡ trace rest
  pollsSilent zero p rest = refl
  pollsSilent (suc n) p rest = pollsSilent n p rest

  nextTicket : Nat → List Connection → Nat
  nextTicket i [] = i
  nextTicket i (_ ∷ cs) = nextTicket (suc i) cs

  successes : ∀ i cs → Run (ready i) (accepting (nextTicket i cs))
  successes i [] = start then end
  successes i (c ∷ cs) =
    start then delivered i c then returned (ok tt) then closeAck i then successes (suc i) cs

  expected : Nat → List Connection → List Action
  expected i [] = accept i ∷ []
  expected i (c ∷ cs) = accept i ∷ handle i c ∷ close i c ∷ expected (suc i) cs

  successTrace : ∀ i cs → trace (successes i cs) ≡ expected i cs
  successTrace i [] = refl
  successTrace i (c ∷ cs) =
    cong (λ rest → accept i ∷ handle i c ∷ close i c ∷ rest) (successTrace (suc i) cs)

  failure : ∀ i c e → Nat → Run (ready i) (failed e)
  failure i c e n =
    start then delivered i c then returned (err e) then polls n closePending (closeAck i then end)

  failureTrace : ∀ i c e n → trace (failure i c e n) ≡ (accept i ∷ handle i c ∷ close i c ∷ [])
  failureTrace i c e n = cong (λ rest → accept i ∷ handle i c ∷ close i c ∷ rest)
                             (pollsSilent n closePending (closeAck i {c} {err e} then end))

  abortDuringCallback : ∀ i c → Run (ready i) aborted
  abortDuringCallback i c = start then delivered i c then abort (waiting callbackActive) then end

  abortDuringClose : ∀ i c r → Run (ready i) aborted
  abortDuringClose i c r = start then delivered i c then returned r then abort (waiting closePending) then end

  callbackAbortTrace : ∀ i c → trace (abortDuringCallback i c) ≡ (accept i ∷ handle i c ∷ [])
  callbackAbortTrace i c = refl

  closeAbortTrace : ∀ i c r → trace (abortDuringClose i c r) ≡ (accept i ∷ handle i c ∷ close i c ∷ [])
  closeAbortTrace i c r = refl
