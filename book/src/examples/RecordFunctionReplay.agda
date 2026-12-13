{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordFunctionReplay where

open import FunctionTerms

module Model where
  record Frame (D : Nat → Set) : Set where
    constructor frame
    field
      index : Nat
      left : D index
      right : D (suc index)
  open Frame

  data Tree : Nat → Set where
    tip : (k : Nat) → Tree k
    fork : (Nat → Frame Tree) → Tree 0

  module Elim (P : (i : Nat) → Tree i → Set) (base : (k : Nat) → P k (tip k)) where
    record Answers (f : Frame Tree) : Set where
      constructor answers
      field
        atLeft : P (index f) (left f)
        atRight : P (suc (index f)) (right f)

    Branch = (f : Nat → Frame Tree) → ((a : Nat) → Answers (f a)) → P 0 (fork f)

    rec : Branch → ∀ {i} (t : Tree i) → P i t
    rec b (tip k) = base k
    rec b (fork f) = b f (λ a → answers (rec b (left (f a))) (rec b (right (f a))))

    step : ∀ b f → rec b (fork f) ≡ b f (λ a → answers (rec b (left (f a))) (rec b (right (f a))))
    step b f = refl

  module Score = Elim (λ _ _ → Nat) (λ i → i)
  open Score.Answers

  follow : Score.Branch
  follow f ih = atRight (ih 3)

  children : Nat → Frame Tree
  children i = frame i (tip i) (tip (suc i))

  right-at-three : Score.rec follow (fork children) ≡ 4
  right-at-three = refl
  left-at-three : Score.rec (λ f ih → atLeft (ih 3)) (fork children) ≡ 3
  left-at-three = refl
  right-at-zero : Score.rec (λ f ih → atRight (ih 0)) (fork children) ≡ 1
  right-at-zero = refl

module Raw where
  open import Agda.Builtin.Maybe using (Maybe; just)
  open import Agda.Builtin.Sigma using (_,_)
  open import FunctionTyping using (nil; param)
  open import FunctionConversion using (U)
  open import FunctionBinders using (result; bind)
  open import FunctionNormalization using (module WithBudget)
  open import RecordFieldComparison using (Attempt; done; invalid; decision; andThen)
  open import PositiveFields using (left; right; tag)
  open import RecordChildren using (Frame; leaf; row; module Open)

  -- N : U 0, s : N → N, D : N → U 0, then the three fields in declaration order.
  base = param (param (param nil (U 0)) (Pi (var 0) (var 1))) (Pi (var 1) (U 0))
  fields : Frame
  fields = row ((tag , leaf (var 2)) ∷ (left , leaf (App (var 1) (var 0))) ∷
                (right , leaf (App (var 2) (App (var 3) (var 1)))) ∷ [])
  module B = Open base 0 (bind (var 2) (result (U 0))) 0 fields

  call : Term → Term → Term → Term
  call g n t = App (App g n) t

  -- F and its selectors are opaque. Assume Answers : F → U 0 and a function intro.
  motive = param base B.motive
  rec = param motive (Pi (var 3) (Pi (App (var 2) (var 0)) (call (var 2) (var 1) (var 0))))
  frame = param rec (U 0)
  index = param frame (Pi (var 0) (var 6))
  first = param index (Pi (var 1) (App (var 5) (App (var 1) (var 0))))
  second = param first (Pi (var 2) (App (var 6) (App (var 7) (App (var 2) (var 0)))))
  answers = param second (Pi (var 3) (U 0))

  -- Under q : F, both arguments to intro use q's own index.
  n = App (var 4) (var 0)
  L = call (var 7) n (App (var 3) (var 0))
  R = call (var 7) (App (var 9) n) (App (var 2) (var 0))
  intro = param answers (Pi (var 4) (Pi L (Pi (ren suc R) (App (var 3) (var 2)))))

  -- z : N, fork : (N → F) → D z, b : (g : N → F) → ((a : N) → Answers (g a)) → P z (fork g).
  z = param intro (var 10)
  fork = param z (Pi (Pi (var 11) (var 7)) (App (var 10) (var 1)))
  -- In a function body the two newest bindings are its input and the function.
  q = App (var 1) (var 0)
  branch = param fork (Pi (Pi (var 12) (var 8)) (Pi (Pi (var 13) (App (var 5) q))
                     (call (var 11) (var 3) (App (var 2) (var 1)))))
  -- Γ, newest first: f, b, fork, z, intro, Answers, right, left, index, F, rec, P, D, s, N.
  Γ = param branch (Pi (var 13) (var 9))
  Δ = param Γ (var 14)

  replay : Term → Term → Attempt Term
  replay T t = andThen (decision (WithBudget.replay 0 Γ T t)) λ _ → done t

  goal : Term → Term
  goal f = call (var 11) (var 3) (App (var 2) f)
  -- Check the generated term against these calls written directly in Δ.
  left-call = call (var 11) (App (var 9) q) (App (var 8) q)
  right-call = call (var 11) (App (var 14) (App (var 9) q)) (App (var 7) q)
  step = call (var 1) (var 0) (Lam (var 14) (App (var 6) q)
           (App (call (var 5) q left-call) right-call))

  -- In declaration order the contributing keys are left (1) and right (2).
  assemble : Maybe Frame → Attempt Term
  assemble (just (row ((1 , leaf x) ∷ (2 , leaf y) ∷ []))) =
    done (call (var 1) (var 0)
          (Lam (var 14) (App (var 6) q) (App (call (var 5) q x) y)))
  assemble _ = invalid

  generate : Term → Attempt Term
  generate receiver =
    let values = row ((right , leaf (App (var 7) q)) ∷ (tag , leaf (App (var 9) receiver)) ∷
                      (left , leaf (App (var 8) q)) ∷ [])
    in andThen (B.check 0 Δ values (var 12 ∷ var 13 ∷ var 14 ∷ var 15 ∷ []) (var 11))
               λ a → assemble (B.Instance.Applied.terms a)

  exact-step : generate q ≡ done step
  exact-step = refl
  typed : replay (goal (var 0)) step ≡ done step
  typed = refl

  swapped : andThen (assemble (just (row ((left , leaf right-call) ∷ (right , leaf left-call) ∷ []))))
                    (replay (goal (var 0))) ≡ invalid
  swapped = refl
  other-input : generate (App (var 1) (App (var 14) (var 0))) ≡ invalid
  other-input = refl

  expanded = Lam (var 14) (var 10) q
  expansion-checks : replay (Pi (var 14) (var 10)) expanded ≡ done expanded
  expansion-checks = refl
  changed-parent : replay (goal expanded) step ≡ invalid
  changed-parent = refl
