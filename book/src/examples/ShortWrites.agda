{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ShortWrites where

open import Agda.Builtin.Sigma using (Σ; _,_)
open import FunctionTerms using (Nat; zero; suc; List; []; _∷_; _≡_; refl; cong)
open import WellFounded using (Acc; intro; wfRec; _<_; _≤_; z≤; s≤; reflexive; transitive; accessible)

module Writer (Byte Error : Set) where
  length : List Byte → Nat
  length [] = 0
  length (_ ∷ xs) = suc (length xs)

  -- Tail ys xs witnesses removal of a nonempty prefix of xs.
  data Tail : List Byte → List Byte → Set where
    one : ∀ {b bs} → Tail bs (b ∷ bs)
    more : ∀ {ys b bs} → Tail ys bs → Tail ys (b ∷ bs)

  prefix : ∀ {ys xs} → Tail ys xs → List Byte → List Byte
  prefix (one {b}) zs = b ∷ zs
  prefix (more {b = b} cut) zs = b ∷ prefix cut zs

  rejoins : ∀ {ys xs} (cut : Tail ys xs) → prefix cut ys ≡ xs
  rejoins one = refl
  rejoins (more {b = b} cut) = cong (b ∷_) (rejoins cut)

  raise-bound : ∀ {i j} → i ≤ j → i ≤ suc j
  raise-bound z≤ = z≤
  raise-bound (s≤ p) = s≤ (raise-bound p)

  shorter : ∀ {ys xs} → Tail ys xs → length ys < length xs
  shorter (one {bs = bs}) = s≤ (reflexive (length bs))
  shorter (more cut) = raise-bound (shorter cut)

  suffix-access : ∀ xs → Acc _<_ (length xs) → Acc Tail xs
  suffix-access xs (intro _ down) = intro xs λ ys cut →
    suffix-access ys (down (length ys) (shorter cut))

  access : ∀ xs → Acc Tail xs
  access xs = suffix-access xs (accessible (length xs))

  data Reply (xs : List Byte) : Set where
    wrote : ∀ {ys} → Tail ys xs → Reply xs
    noProgress : Error → Reply xs

  data Outcome : Set where
    complete : Outcome
    stopped : Error → List Byte → Outcome

  data Plan : Set where
    pure : Outcome → Plan
    send : (b : Byte) (bs : List Byte) → (Reply (b ∷ bs) → Plan) → Plan

  front : (xs : List Byte) → ((ys : List Byte) → Tail ys xs → Plan) → Plan
  front [] _ = pure complete
  front xs@(b ∷ bs) go = send b bs λ where
    (wrote {ys} cut) → go ys cut
    (noProgress e) → pure (stopped e xs)

  drain : (xs : List Byte) → Acc Tail xs → Plan
  drain = wfRec (List Byte) Tail (λ _ → Plan) front

  data Trace : Set where
    done : Outcome → Trace
    answered : ∀ {xs} → Reply xs → Trace → Trace

  -- Prepend bytes actually accepted at each write to the returned suffix.
  reconstruct : Trace → List Byte
  reconstruct (done complete) = []
  reconstruct (done (stopped _ xs)) = xs
  reconstruct (answered (wrote cut) t) = prefix cut (reconstruct t)
  reconstruct (answered (noProgress _) t) = reconstruct t

  calls : Trace → Nat
  calls (done _) = 0
  calls (answered _ t) = suc (calls t)

  module Run (S : Set) (answer : (b : Byte) (bs : List Byte) → S → Σ S (λ _ → Reply (b ∷ bs))) where
    run : Plan → S → Trace
    run (pure x) _ = done x
    run (send b bs k) s with answer b bs s
    ... | next , r = answered r (run (k r) next)

    preserves : ∀ xs (a : Acc Tail xs) s → reconstruct (run (drain xs a) s) ≡ xs
    preserves [] (intro _ _) _ = refl
    preserves (b ∷ bs) (intro _ down) s with answer b bs s
    ... | next , wrote {ys} cut rewrite preserves ys (down ys cut) next = rejoins cut
    ... | next , noProgress _ = refl

    bounded : ∀ xs (a : Acc Tail xs) s → calls (run (drain xs a) s) ≤ length xs
    bounded [] (intro _ _) _ = z≤
    bounded (b ∷ bs) (intro _ down) s with answer b bs s
    ... | next , wrote {ys} cut = transitive (s≤ (bounded ys (down ys cut) next)) (shorter cut)
    ... | next , noProgress _ = s≤ z≤

module Example where
  open import Agda.Builtin.Bool using (Bool; true; false)
  open import Agda.Builtin.Unit using (⊤; tt)
  open Writer Nat ⊤

  -- Accept at most two entries on the first attempt, then report no progress.
  answer : (b : Nat) (bs : List Nat) → Bool → Σ Bool (λ _ → Reply (b ∷ bs))
  answer b [] true = false , wrote one
  answer b (_ ∷ _) true = false , wrote (more one)
  answer b bs false = false , noProgress tt

  open Run Bool answer
  input = 17 ∷ 0 ∷ 42 ∷ []
  two-then-stop : run (drain input (access input)) true ≡
    answered (wrote (more one)) (answered (noProgress {xs = 42 ∷ []} tt) (done (stopped tt (42 ∷ []))))
  two-then-stop = refl

  resume-suffix : run (drain (42 ∷ []) (access (42 ∷ []))) true ≡
    answered (wrote one) (done complete)
  resume-suffix = refl
