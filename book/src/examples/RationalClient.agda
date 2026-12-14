{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RationalClient where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Nat using (_+_)
open import Agda.Builtin.Maybe using (just)
open import RawTerms true
open import RawConversion true using (U; _⇒_; step; Select; pick; projectβ; stayFields; beta; stay)
open import RawTyping true using (Context; _⊢_∶_; substitute; lambda; variable′; hereP; renameTyped; weakenP)
open import RawDefinitions true using (raw; reverse; dropRaised)
import RawDefinitions true as D
import RawExchange true as X
open import FunctionConversion using (Empty)
import PreludeExports as P
import PreludeRationals as L
open import ArithmeticScope using (module J; copy; ordinary; cast)
import RationalWitness as W
open import TargetEmbedding using (embed; rename)
import PreludeSites as Sites
open import RecordConversion using (select)
open import RawEquality true using (yes)

-- The client type-checks with the thirteen-field signature alone.
carrier : Term → Term
carrier p = Get on 2 p
pass : Term → Term
pass p = Lam (carrier p) (ren suc (carrier p)) (var 0)
signature : Term → Term
signature p = Pi (carrier p) (ren suc (carrier p))

publicType : P.Client.Γ ⊢ carrier (var 0) ∶ U 0
publicType = P.R.checked P.Client.Γ (U 0) (carrier (var 0)) refl

publicFunction : P.Client.Γ ⊢ pass (var 0) ∶ signature (var 0)
publicFunction = lambda publicType (renameTyped weakenP publicType) (variable′ hereP)

module Given {Γ : Context} {p} (valid : Γ ⊢ p ∶ P.R.row) where
  module Client = P.Client.Use valid
  formed : Γ ⊢ carrier p ∶ U 0
  formed = substitute Client.m publicType
  function : Γ ⊢ pass p ∶ signature p
  function = substitute Client.m publicFunction

Rat = carrier L.prelude

fieldAt : ∀ k {ks row xs} {s : Select k ks} → select k ks ≡ yes s →
  Get on k (Rec on ks row xs) ⇒ pick s xs
fieldAt k {xs = xs} {s} _ = projectβ s (stayFields xs)

read : Rat ⇒ Sites.branded (Sites.row Sites.rational)
read = fieldAt 2 refl
readNat : Get on 0 L.prelude ⇒ Sites.branded (Sites.row Sites.natural)
readNat = fieldAt 0 refl
readInt : Get on 1 L.prelude ⇒ Sites.branded (Sites.row Sites.signed)
readInt = fieldAt 1 refl

same : sub (P.shift 29) (embed W.rat) ≡ Sites.branded (Sites.row Sites.rational)
same = D.asRenaming (λ i → 29 + i) (embed W.rat)
  ∙ (sym (rename (λ i → 29 + i) (λ i → 29 + i) (λ _ → refl) W.rat) ∙ W.exported)

open import RationalLiteral using (Signed; Canonical; nonnegative; valid-sound)
import ArithmeticConversion as A
import ArithmeticSeparation as S
open import PreludeArithmetic using (module Later; keep)

-- A raw substitution turns each head applied to one argument into its own
-- universe number. Record conversion cannot equate two different levels.
heads : ∀ {i j x y} → X.Converts (App (var i) x) (App (var j) y) → i ≡ j
heads {i} {j} {x} {y} p = X.levels (X.follows (X.backwards (code i x))
  (X.follows (D.substAll tag p) (code j y)))
  where
    tag : Sub
    tag n = Lam (U 0) (U 0) (U n)
    code : ∀ i x → X.Converts (sub tag (App (var i) x)) (U i)
    code i x = X.reduces (step (beta (stay (U i)) (stay (sub tag x))))

-- Instantiate the client with the finished prelude, then supply the literal.
module Use (Γ : Context) (included : P.before 29 Γ ≡ just A.Δ)
           (p : Term) (given : Γ ⊢ p ∶ P.R.row)
           (eq : carrier p ⇒ Sites.branded (Sites.row Sites.rational)) where
  module Client = Given given
  open Later 29 Γ included public
  value : Signed → Nat → Term
  value n d = sub σ (S.literal n d)

  checked : ∀ n d → Canonical n d → Γ J.⊢ value n d ∶ carrier p
  checked n d c = J.convert (cast same (build n d c)) (copy Client.formed)
    (ordinary (reverse (raw (step eq))))

  received : ∀ n d → Canonical n d → Γ J.⊢ App (pass p) (value n d) ∶ carrier p
  received n d c = cast (dropRaised (value n d) (carrier p))
    (J.apply′ (copy Client.function) (checked n d c))

  required : ∀ n d {f A} → Γ J.⊢ App f (value n d) ∶ A → Canonical n d
  required n d (J.apply′ f a) = necessary n d a
  required n d (J.convert t _ _) = required n d t

  apart : ∀ {T B} j → S.θ j ≡ var j → (1 ≡ j → Empty) →
    T ⇒ App (var (29 + j)) B → carrier p Calls.∼ T → Empty
  apart {T} {B} j rigid distinct projection inferred = distinct (heads
    (X.follows origin
      (X.follows inferred (X.follows selected (X.reduces (D.equality (cong (λ f → App f (sub image B)) atHead)))))))
    where
      atHead : image (29 + j) ≡ var j
      atHead = cong (sub S.θ) (keep 29 Γ included j) ∙ rigid
      origin : X.Converts (sub S.θ (embed W.rat)) (sub image (carrier p))
      origin = X.follows (X.reduces (D.equality (sym (old (embed W.rat)))))
        (sound (ordinary (D.trans (raw (D.equality same)) (reverse (raw (step eq))))))
      selected = sound (ordinary (raw (step projection)))

  wrong : ∀ {T B} j → S.θ j ≡ var j → (1 ≡ j → Empty) →
    T ⇒ App (var (29 + j)) B → ∀ n d → Γ J.⊢ value n d ∶ T → Empty
  wrong j rigid distinct projection n d t = apart j rigid distinct projection
    (Calls.unique (S.appliedTo (S.appliedTo (S.appliedTo (S.appliedTo (S.named 29)))))
      (checked n d (necessary n d t)) t)

  notNatural : Get on 0 p ⇒ Sites.branded (Sites.row Sites.natural) →
    ∀ n d → Γ J.⊢ value n d ∶ Get on 0 p → Empty
  notNatural = wrong 12 refl (λ ())

  notSigned : Get on 1 p ⇒ Sites.branded (Sites.row Sites.signed) →
    ∀ n d → Γ J.⊢ value n d ∶ Get on 1 p → Empty
  notSigned = wrong 8 refl (λ ())

module Installed = Use L.Δ W.Standard.installed L.prelude L.exports read

half : L.Δ J.⊢ App (pass L.prelude) (Installed.value (nonnegative 1) 2) ∶ Rat
half = Installed.received (nonnegative 1) 2 (valid-sound _ _ refl)

-- Any typing of the call supplies enough evidence to check it again at Rat.
module Exclude {t} (h : S.Spine t)
    (recover : ∀ {T} → L.Δ J.⊢ t ∶ T → L.Δ J.⊢ t ∶ Rat) where
  asNat : L.Δ J.⊢ t ∶ Get on 0 L.prelude → Empty
  asNat p = Installed.apart 12 refl (λ ()) readNat (Installed.Calls.unique h (recover p) p)

  asInt : L.Δ J.⊢ t ∶ Get on 1 L.prelude → Empty
  asInt p = Installed.apart 8 refl (λ ()) readInt (Installed.Calls.unique h (recover p) p)

module Received (n : Signed) (d : Nat) = Exclude {App (pass L.prelude) (Installed.value n d)}
  (S.appliedTo S.annotated) (λ t → Installed.received n d (Installed.required n d t))

asNat : ∀ n d → L.Δ J.⊢ Installed.value n d ∶ Get on 0 L.prelude → Empty
asNat = Installed.notNatural readNat
asInt : ∀ n d → L.Δ J.⊢ Installed.value n d ∶ Get on 1 L.prelude → Empty
asInt = Installed.notSigned readInt
