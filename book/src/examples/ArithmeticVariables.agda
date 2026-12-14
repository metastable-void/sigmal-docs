{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ArithmeticVariables where

open import Agda.Builtin.Bool using (true)
open import RawTerms true
open import RawConversion true using (U; equal; step; beta; stay)
open import RawTyping true using (Valid; param✓; local✓; param; env; _⊢_∶_; apply′; variable′; skipP; hereP; renameTyped; weakenP)
import RawDefinitions true as D
import FunctionTerms as F
import FunctionTyping as T
import FunctionEmbedding as Emb
import ArithmeticConversion as A
import ArithmeticFunctions as L
import ArithmeticTyping as Typing
open import ArithmeticSubstitution using (module Under)
import PreludeRationals as Installed
open import ArithmeticRoots using (old)
open import ArithmeticScope using (module With; placed; Prefix)
open With L.Law using (At; scoped; copy; module J) renaming (Compare to Scoped)
open import PreludeArithmetic using (module Using)
open import RationalLiteral using (nonnegative)
import ArithmeticSeparation as Sem
import RationalWitness as W
import FunctionConversion as FC
import RawConversion true as C
import RawExchange true as X
open import ArithmeticSteps using (Γ; Z; S; module Steps)
open import ArithmeticPreservation using (plus; minus; absOK; minusOK; successorOK; natural)
open import RationalCheck using (N)

module Use (k : Nat) (e : D.Env) where
  open A.Closure L.Law e (placed k) public
  same : ∀ {t} → At k e t t
  same = ordinary (D.raw equal)

  β : ∀ {A B t x} → At k e (App (Lam A B t) x) (t [ x ])
  β {t = t} {x} = ordinary (D.raw (step (beta (stay t) (stay x))))

  -- Both functions receive the same argument. Contract the two redexes.
  apply : ∀ x {A B t u} → At k e (Lam A B t) (Lam A B u) → At k e (t [ x ]) (u [ x ])
  apply x {A} {B} {t} {u} p = trans (reverse (β {A} {B} {t} {x}))
    (trans (app p same) (β {A} {B} {u} {x}))

private
  prefixValid : ∀ k {Γ} → Prefix k Γ → Valid Γ → Valid A.Δ
  prefixValid zero refl g = g
  prefixValid (suc k) p (param✓ g _) = prefixValid k p g
  prefixValid (suc k) p (local✓ g _ _) = prefixValid k p g

module Payload where
  Δ = param A.Δ (A.here N)
  open Use 1 (env Δ)
  n = var 0
  succ = App (placed 1 S) n
  magnitude : F.Term → Term
  magnitude f = App (placed 1 Steps.abs) (App (placed 1 f) n)

  pos : At 1 (env Δ) (magnitude plus) n
  pos = trans (apply n (generated L.positive)) β
  neg : At 1 (env Δ) (magnitude minus) succ
  neg = trans (apply n (generated L.negative)) β

  -- The scrutinee contains the new parameter. Refl proves the reduced type.
  lift : ∀ {t A} → Γ T.⊢ t ∶ A → Δ ⊢ ren suc (A.here t) ∶ ren suc (A.here A)
  lift p = renameTyped weakenP (Emb.typed {Γ = A.At.Δ} (A.At.lift p))

  carrier = placed 1 N
  claim = App (App (App (var 4) carrier) (magnitude minus)) succ
  witness = App (App (var 3) carrier) succ

  formed : Δ ⊢ claim ∶ U 0
  formed = apply′ (apply′ (apply′ (variable′ (skipP (skipP (skipP (skipP hereP))))) (lift natural))
    (apply′ (lift absOK) (apply′ (lift minusOK) (variable′ hereP)))) (apply′ (lift successorOK) (variable′ hereP))

  proves : Δ J.⊢ witness ∶ claim
  proves = J.convert (copy (apply′ (apply′ (variable′ (skipP (skipP (skipP hereP)))) (lift natural))
    (apply′ (lift successorOK) (variable′ hereP)))) (copy formed)
    (scoped 1 Δ refl refl (app (app same (reverse neg)) same))

  -- Reducing the argument to Refl changes both occurrences in its inferred type.
  prior : Valid A.Δ
  prior = prefixValid 29 W.Standard.installed Installed.envOK
  context : Valid Δ
  context = param✓ prior (old natural)
  module StepsHere = Typing.Extended.In 1 Δ refl (Under.known L.Law context)

  original = App (App (App (var 4) carrier) (magnitude minus)) (magnitude minus)
  before : Δ J.⊢ App (App (var 3) carrier) (magnitude minus) ∶ original
  before = copy (apply′ (apply′ (variable′ (skipP (skipP (skipP hereP)))) (lift natural))
    (apply′ (lift absOK) (apply′ (lift minusOK) (variable′ hereP))))
  after : Δ J.⊢ witness ∶ original
  after = StepsHere.argStep (scoped 1 Δ refl refl neg) (StepsHere.negative n) before

  -- Dropping the parameter interprets n as U 0. The encoded successor
  -- exposes a lambda after the brand and payload have been supplied.
  module Model = Using L.Law L.fixed L.root 1 Δ refl

  private
    never : ∀ {A B t} → C.Steps (Lam A B t) (U 0) → C.Empty
    never (C.keep (_ C.▸ _ C.▸ _ C.▸ C.done) C.then more) = never more

    clash : ∀ {A B t} → X.Converts (U 0) (Lam A B t) → C.Empty
    clash q with X.meet-up-to-order q
    ... | X.via a p b rewrite C.universeSteps a with X.fixedUniverse p
    ...   | refl = never b

    different : ∀ {A B D E F G t k x} →
      X.Converts (U 0) (App (App (Lam A B (Lam D E (Lam F G t))) k) x) → C.Empty
    different q = clash (X.follows q (X.reduces (C.chain
      (step (C.keep (beta (stay _) (stay _) C.▸ stay _ C.▸ C.done)))
      (step (beta (stay _) (stay _))))))

  wrongBranch : Scoped (env Δ) (magnitude minus) n → C.Empty
  wrongBranch q = different (X.follows (X.backwards (Model.sound q))
    (Model.sound (scoped 1 Δ refl refl neg)))

  unreduced : ∀ {B} → Δ J.⊢ sub Model.σ (Sem.literal (nonnegative 2) 4) ∶ B → FC.Empty
  unreduced t = W.unreduced (W.Standard.accepts (nonnegative 2) 4 (Model.necessary (nonnegative 2) 4 t))

module Branches where
  -- M : Nat → U 0, z : M Zero, h : (i : Nat) → M i → M (S i), n : Nat.
  motive = Pi (A.here N) (U 0)
  start = App (var 0) (placed 1 Z)
  method = Pi (placed 2 N) (Pi (App (var 2) (var 0))
    (App (var 3) (App (placed 4 S) (var 1))))
  Δ = param (param (param (param A.Δ motive) start) method) (placed 3 N)
  open Use 4 (env Δ)
  M = var 3
  z = var 2
  h = var 1
  n = var 0
  fold = App (App (App (placed 4 (F.var 5)) M) z) h

  initial : At 4 (env Δ) (App fold (placed 4 Z)) z
  initial = apply h (apply z (apply M (generated L.initial)))

  advance : At 4 (env Δ) (App fold (App (placed 4 S) n)) (App (App h n) (App fold n))
  advance = apply n (apply h (apply z (apply M (generated L.advance))))
