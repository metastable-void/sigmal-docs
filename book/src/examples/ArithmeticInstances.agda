{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ArithmeticInstances where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (snd)
open import RawTerms true
open import RawConversion true using (U)
import RawTyping true as T
import RawDefinitions true as D
import FunctionTerms as F
open import RawTyping true using (Context; _⊢_∶_; param; env; lambdaParts; module LambdaParts;
  variable′; hereP; skipP; apply′; renameTyped; weakenP)
import FunctionConversion as FC
open import ArithmeticRoots using (old; run; method; module Installed)
import ArithmeticTyping as Typing
import ArithmeticConversion as A
import ArithmeticFunctions as L
open import ArithmeticVariables using (module Payload; module Branches)
open import ArithmeticScope using (module With; placed; Prefix)
open import ArithmeticSubstitution using (module Under)
open import PreludeExports using (shift; earlier)
open import RationalCheck using (N)
open import ArithmeticPreservation using (absOK; plus; plusOK; minus; minusOK; successorOK)
open import ArithmeticSteps using (S; Z)
open With L.Law using (Compare; scoped)
module P = Payload
module B = Branches

-- Recover the open bodies of the checked functions at their declared result types.
private
  body : ∀ {Δ A B t T} → Δ ⊢ Lam A B t ∶ T → param Δ A ⊢ t ∶ B
  body p = LambdaParts.term (lambdaParts p)

  left : ∀ {X Y : Set} → FC.Both X Y → X
  left (FC.both p _) = p
  right : ∀ {X Y : Set} → FC.Both X Y → Y
  right (FC.both _ q) = q

record Checked (C : D.Env → Term → Term → Set) (Δ : Context) (x y T : Term) : Set where
  constructor checked
  module H = T.Judgments C
  field
    input : Δ H.⊢ x ∶ T
    output : Δ H.⊢ y ∶ T
    equation : Compare (env Δ) x y

positive : Checked D.In P.Δ (P.magnitude plus) P.n P.carrier
positive = checked (apply′ (P.lift absOK) (apply′ (P.lift plusOK) (variable′ hereP)))
  (variable′ hereP) (scoped 1 P.Δ refl refl P.pos)

negative : Checked D.In P.Δ (P.magnitude minus) P.succ P.carrier
negative = checked (apply′ (P.lift absOK) (apply′ (P.lift minusOK) (variable′ hereP)))
  (apply′ (P.lift successorOK) (variable′ hereP)) (scoped 1 P.Δ refl refl P.neg)

initial : Checked D.In B.Δ (App B.fold (placed 4 Z)) B.z (App B.M (placed 4 Z))
initial = checked
  (renameTyped weakenP (body (body (body (old (left (snd (L.typed L.initial))))))))
  (variable′ (skipP (skipP hereP))) (scoped 4 B.Δ refl refl B.initial)

advance : Checked D.In B.Δ (App B.fold (App (placed 4 S) B.n)) (App (App B.h B.n) (App B.fold B.n))
  (App B.M (App (placed 4 S) B.n))
advance = checked (body (body (body (body (old (left pair))))))
  (body (body (body (body (old (right pair)))))) (scoped 4 B.Δ refl refl B.advance)
  where pair = snd (L.typed L.advance)

open Checked using (input; output; equation)

-- Type uniqueness lets ordinary record typing carry the step at every
-- type assigned to this instance of the call, including a converted one.
preserves : ∀ {Δ Θ σ t u A C} → T.Valid Θ → T.Assigns Δ Θ σ → Checked D.In Δ t u A →
            Θ ⊢ sub σ t ∶ C → Θ ⊢ sub σ u ∶ C
preserves g m p q = T.convert (T.substitute m (output p))
  (T.Formed.formation (T.typeFormed g q)) (T.unique (T.substitute m (input p)) q)

-- Substituting a parameter must preserve the definitions below it.
supplyDefs : ∀ {e e′ σ} x → D.Respects e e′ σ → D.Respects (D.assume e) e′ (consSub x σ)
supplyDefs {σ = σ} x defs (D.pastVar {v = v} q)
  rewrite subRen (consSub x σ) suc σ (λ _ → refl) v = defs q

-- A caller may use the original arithmetic judgment for both endpoints.
-- Only the equation between them needs the stronger comparison.
module Caller (Law : F.Term → F.Term → Set) where
  open With Law using (module J; copy; cast)
  open Under Law using (Gives; module Gives; substitute)
  open Gives

  specialize : ∀ {Δ Θ σ t u A} → Gives Δ Θ σ → Checked D.In Δ t u A →
    Checked (With.Compare Law) Θ (sub σ t) (sub σ u) (sub σ A)
  specialize m p = checked (substitute m (copy (input p))) (substitute m (copy (output p)))
    (With.move L.Law (k m) (j m) _ _ _ (source m) (target m) (defs m) (fixed m) (equation p))

  start : ∀ l Θ → Prefix l Θ → Gives A.Δ Θ (shift l)
  k (start l Θ pf) = 0
  j (start l Θ pf) = l
  source (start l Θ pf) = refl
  target (start l Θ pf) = pf
  fixed (start l Θ pf) i = refl
  defs (start l Θ pf) = T.Assigns.equations (earlier l Θ pf)
  typed (start l Θ pf) q = copy (T.Assigns.typed (earlier l Θ pf) q)

  supply : ∀ {Δ Θ σ x} A → Gives Δ Θ σ → Θ J.⊢ x ∶ sub σ A → Gives (param Δ A) Θ (consSub x σ)
  k (supply A m p) = suc (k m)
  j (supply A m p) = j m
  source (supply A m p) = source m
  target (supply A m p) = target m
  fixed (supply A m p) i = fixed m i
  defs (supply {x = x} A m p) = supplyDefs x (defs m)
  typed (supply {σ = σ} {x} A m p) hereP = cast (sym (subRen (consSub x σ) suc σ (λ _ → refl) A)) p
  typed (supply {σ = σ} {x} A m p) (skipP {B = B} q) =
    cast (sym (subRen (consSub x σ) suc σ (λ _ → refl) B)) (typed m q)

  module At (l : Nat) (Θ : Context) (pf : Prefix l Θ) where
    nat = placed l N
    step : Term → Term
    step = method nat (placed l S)

    signed : ∀ {n} → Θ J.⊢ n ∶ nat → Gives P.Δ Θ (consSub n (shift l))
    signed p = supply (A.here N) (start l Θ pf) p

    args : Term → Term → Term → Term → Sub
    args M z h n = consSub n (consSub h (consSub z (consSub M (shift l))))

    fold : ∀ {M z h n} → Θ J.⊢ M ∶ Pi nat (U 0) → Θ J.⊢ z ∶ App M (placed l Z) →
           Θ J.⊢ h ∶ step M → Θ J.⊢ n ∶ nat → Gives B.Δ Θ (args M z h n)
    fold a b c d = supply (placed 3 N)
      (supply B.method (supply B.start (supply B.motive (start l Θ pf) a) b) c) d

-- Both sides receive the same raw arguments. Typing is needed for preservation.
module Dependent (l : Nat) (Θ : Context) (pf : Prefix l Θ) (g : Under.Known L.Law Θ) where
  open Installed.Types l Θ pf using (elim; zeroN; succ)
  open Typing.Extended.In l Θ pf g
  module Here = Caller.At L.Law l Θ pf

  place : ∀ M z h n {x y} → Compare (env B.Δ) x y →
          Compare (env Θ) (sub (Here.args M z h n) x) (sub (Here.args M z h n) y)
  place M z h n = With.move L.Law 4 l B.Δ Θ (Here.args M z h n) refl pf
    (supplyDefs n (supplyDefs h (supplyDefs z (supplyDefs M
      (T.Assigns.equations (earlier l Θ pf)))))) (λ _ → refl)

  zeroArgument : ∀ f M z h → Preserves (App f (App (run elim M z h) zeroN)) (App f z)
  zeroArgument f M z h = argStep (place M z h zeroN (scoped 4 B.Δ refl refl B.initial)) (zeroStep M z h)

  nextArgument : ∀ f M z h n → Preserves (App f (App (run elim M z h) (App succ n)))
                 (App f (App (App h n) (App (run elim M z h) n)))
  nextArgument f M z h n = argStep (place M z h n (scoped 4 B.Δ refl refl B.advance)) (nextStep M z h n)
