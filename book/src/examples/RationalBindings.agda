{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RationalBindings where

open import Agda.Builtin.Bool using (true)
open import RawTerms true hiding (literal)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawTyping true using (nil; substitute; local; env; _⊢_∶_; variable′; hereD; product; renameTyped; weakenP; weakenD)
open import RawConversion true using (U; step; renStep; _⇒_; Empty)
import RawDefinitions true as D
import StringKeyAdapter as Adapter
import PreludeExports as P
import PreludeRationals as L
open import ArithmeticScope using (module J; copy; ordinary)
import RationalWitness as W
import ArithmeticSeparation as S
open import TargetEmbedding using (embed)
open import PreludeArithmetic using (module Later)
open import RationalClient using (carrier; signature; pass; module Given; module Installed; Rat; same; read)
open import RationalLiteral using (Signed; Canonical; nonnegative; valid-complete)

Γ₁ = local L.Δ P.R.row L.prelude
Γ₂ = local Γ₁ (signature (var 0)) (pass (var 0))

rowType : L.Δ ⊢ P.R.row ∶ U 1
rowType = substitute Adapter.Link.vacant (P.R.checked nil (U 1) P.R.row refl)

prelude : Γ₁ ⊢ var 0 ∶ P.R.row
prelude = variable′ hereD

module Local = Given prelude
functionType : Γ₁ ⊢ signature (var 0) ∶ U 0
functionType = product Local.formed (renameTyped weakenP Local.formed)

module Body = Later 31 Γ₂ W.Standard.installed

raise : Term → Term
raise t = ren suc (ren suc t)

two : ∀ t → raise (sub (P.shift 29) t) ≡ sub (P.shift 31) t
two t = cong (ren suc) (renSub suc (P.shift 29) (P.shift 30) (λ _ → refl) t)
      ∙ renSub suc (P.shift 30) (P.shift 31) (λ _ → refl) t

-- In the call, position zero holds pass and position one holds the prelude.
underBindings : ∀ e p f t a → carrier p ⇒ a → sub (P.shift 29) t ≡ a →
  D.In (D.define (D.define e p) f) (carrier (var 1)) (sub (P.shift 31) t)
underBindings e p f t a proj eq =
  D.trans (D.instances (λ _ → var 1) (λ _ → raise p) (carrier (var 0))
    (λ _ → D.unfold (D.pastDef D.newest)))
  (D.trans (D.raw (step (renStep suc (renStep suc proj))))
    (D.raw (D.equality (cong raise (sym eq) ∙ two t))))

agreement : D.In (env Γ₂) (carrier (var 1)) (sub (P.shift 31) (embed W.rat))
agreement = underBindings (env L.Δ) L.prelude (pass (var 0)) (embed W.rat) _ read same

unit : Term → Term → Term → Term → Term
unit p f h x = Let P.R.row p (Let (signature (var 0)) f (App h (raise x)))

-- Test both bindings before any substitution can discard an unused definition.
Shape : Term → Term → Set
Shape f h = _≡_ {A = Σ Term (λ _ → Term)} (f , h) (pass (var 0) , var 0)

callee : ∀ f h → Shape f h → (h [ f ]) ≡ pass (var 0)
callee ._ ._ refl = refl

module Literal (n : Signed) (d : Nat) where
  literal = Installed.value n d

  useAt : ∀ {t u A} → t ≡ u → Γ₂ J.⊢ u ∶ A → Γ₂ J.⊢ t ∶ A
  useAt refl b = b

  module Valid (valid : Canonical n d) where
    argument : Γ₂ J.⊢ raise literal ∶ carrier (var 1)
    argument = useAt (two (S.literal n d)) (J.convert (Body.build n d valid)
      (copy (renameTyped weakenD Local.formed)) (ordinary (D.reverse agreement)))

    call : Γ₂ J.⊢ App (var 0) (raise literal) ∶ carrier (var 1)
    call = J.apply′ (J.variable′ hereD) argument

    boundFunction : Γ₁ J.⊢ Let (signature (var 0)) (pass (var 0)) (App (var 0) (raise literal)) ∶ carrier (var 0)
    boundFunction = J.let′ (copy functionType) (copy Local.function) call

    whole : L.Δ J.⊢ unit L.prelude (pass (var 0)) (var 0) literal ∶ Rat
    whole = J.let′ (copy rowType) (copy L.exports) boundFunction

    resolved : ∀ f h → Shape f h → L.Δ J.⊢ unit L.prelude f h literal ∶ Rat
    resolved ._ ._ refl = whole

  -- Look through conversions at each let and at the application.
  fromCall : ∀ {T} → Γ₂ J.⊢ App (var 0) (raise literal) ∶ T → Canonical n d
  fromCall (J.apply′ _ x) = Body.necessary n d (useAt (sym (two (S.literal n d))) x)
  fromCall (J.convert t _ _) = fromCall t

  fromFunction : ∀ {T} → Γ₁ J.⊢ Let (signature (var 0)) (pass (var 0))
    (App (var 0) (raise literal)) ∶ T → Canonical n d
  fromFunction (J.let′ _ _ t) = fromCall t
  fromFunction (J.convert t _ _) = fromFunction t

  required : ∀ {T} → L.Δ J.⊢ unit L.prelude (pass (var 0)) (var 0) literal ∶ T → Canonical n d
  required (J.let′ _ _ t) = fromFunction t
  required (J.convert t _ _) = required t

unreduced : ∀ {T} → L.Δ J.⊢ unit L.prelude (pass (var 0)) (var 0)
  (Installed.value (nonnegative 2) 4) ∶ T → Empty
unreduced t with valid-complete _ _ (Literal.required (nonnegative 2) 4 t)
... | ()
