{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module PreludeOrigins where

open import PreludeSites using (Role; natural; signed; rational; boolean; singleton; unit; text;
  bytes; terminated; sequence; bounded; copy; row; binder; Uses; installed)
open import FunctionTerms using (Nat; _≡_; refl; cong; sym; _∙_)
open import FunctionConversion using (Both; both)
open import FunctionNormalization using (natEq)
open import LocalSiteReplay using (Value; brand; pair; Anchor; first; module Owner; bind; site; var; newest)
open import SiteBindings using (module Import; sameOrigin)
open import ClosedSymbols using (doneValue)
open import RecordFieldComparison using (Attempt; done; invalid; pending)
import SymbolBootstrap as S

open Owner Nat Nat Anchor using (Origin; at; module Declaration)
module N = S.Routes Nat
module O = S.Routes Origin
open S.Inference Nat natEq using (infer)

-- The profile pins a key declaration for each type. Unit and unit share one.
source : Role → Nat
source natural = 3
source signed = 5
source rational = 7
source boolean = 9
source singleton = 11
source unit = 11
source text = 13
source bytes = 15
source terminated = 17
source sequence = 19
source bounded = 21
source copy = 23

expected : Role → Origin
expected e = at (source e) 7 (brand first) first

-- The order here is just the order of leaves in one resolver fixture.
tree : ∀ {K : Set} → (Role → K) → Value K
tree f = pair (pair (group natural signed rational) (group boolean singleton unit))
              (pair (group text bytes terminated) (group sequence bounded copy))
  where group = λ x y z → pair (brand (f x)) (pair (brand (f y)) (brand (f z)))

-- Read the correspondence in both directions to detect merges and splits.
originAt = N.load (tree expected) (infer (tree binder))
indexOf = O.load (tree binder) (S.Inference.infer Origin sameOrigin (tree expected))

Matches : Role → Origin → Set
Matches e s = Both (originAt (binder e) ≡ done s) (indexOf s ≡ done (binder e))

matched : ∀ e → Matches e (expected e)
matched natural = both refl refl
matched signed = both refl refl
matched rational = both refl refl
matched boolean = both refl refl
matched singleton = both refl refl
matched unit = both refl refl
matched text = both refl refl
matched bytes = both refl refl
matched terminated = both refl refl
matched sequence = both refl refl
matched bounded = both refl refl
matched copy = both refl refl

module Client (src : Value Origin) (encoded : Value Nat) (table : N.Table) where
  module I = Import src encoded table
  check : Role → Nat → Attempt Origin
  check e n = I.confirm n (expected e)

  Linked : Role → Nat → Origin → Set
  Linked e n s = Both (Uses (row e)) (Both (Matches e s) (N.load src table n ≡ done s))

  linked : ∀ e n {s} → check e n ≡ done s → Linked e n s
  linked e n ok = both (installed e) (join (I.confirmed n (expected e) ok))
    where
      join : ∀ {s} → Both (expected e ≡ s) (I.Evidence n s) → Both (Matches e s) (N.load src table n ≡ done s)
      join (both refl (both good (both _ every))) = both (matched e) (every table good)

  Accepts : (Role → Nat) → Set
  Accepts slots = ∀ e → check e (slots e) ≡ done (expected e)

-- The two sites coincide exactly when the two recovered origins do.
preserve : ∀ {e f a b} → Matches e a → Matches f b → binder e ≡ binder f → a ≡ b
preserve (both p _) (both q _) eq = doneValue ((sym p ∙ cong originAt eq) ∙ q)
reflect : ∀ {e f a b} → Matches e a → Matches f b → a ≡ b → binder e ≡ binder f
reflect (both _ p) (both _ q) eq = doneValue ((sym p ∙ cong indexOf eq) ∙ q)

-- This numbering starts at 1. Slot 7 is unused, and slots 5 and 6 alias.
slot : Role → Nat
slot natural = 1
slot signed = 2
slot rational = 3
slot boolean = 4
slot singleton = 5
slot unit = 6
slot text = 8
slot bytes = 9
slot terminated = 10
slot sequence = 11
slot bounded = 12
slot copy = 13

-- Normalize each producer's key = @{}; key before resolving the client.
producer : Nat → Value Origin
producer natUnit = pair (pair (group natUnit 5 7) (group 9 11 11))
                        (pair (group 13 15 17) (group 19 21 23))
  where
    key : Nat → Value Origin
    key u = Declaration.close u 7 (λ a → a) (bind (site first) (var newest))
    group = λ u v w → pair (key u) (pair (key v) (key w))

refs = tree slot
table = infer refs
module Original = Client (producer 3) refs table
accepted : Original.Accepts slot
accepted natural = refl
accepted signed = refl
accepted rational = refl
accepted boolean = refl
accepted singleton = refl
accepted unit = refl
accepted text = refl
accepted bytes = refl
accepted terminated = refl
accepted sequence = refl
accepted bounded = refl
accepted copy = refl

-- The actual decoder and the map out of the installed context agree.
resolved : ∀ e → Original.Linked e (slot e) (expected e)
resolved e = Original.linked e (slot e) (accepted e)

alias : Original.check unit (slot singleton) ≡ done (expected unit)
alias = refl
wrong : Original.check natural (slot signed) ≡ invalid
wrong = refl
absent : Original.check natural 7 ≡ pending
absent = refl

swap : Role → Nat
swap natural = slot signed
swap signed = slot natural
swap e = slot e

module Renamed = Client (producer 3) (tree swap) (infer (tree swap))
renumbered : Renamed.check natural (swap natural) ≡ done (expected natural)
renumbered = refl

module Copy = Client (producer 4) refs table
wrongUnit : Copy.check natural (slot natural) ≡ invalid
wrongUnit = refl

crossed : Original.check bounded (slot sequence) ≡ invalid
crossed = refl

badCopy : Original.check terminated (slot copy) ≡ invalid
badCopy = refl

module Stale = Client (producer 3) (tree swap) table
outdated : Stale.check unit (slot unit) ≡ invalid
outdated = refl

merge : Role → Nat
merge bounded = slot natural
merge e = slot e

module Conflict = Client (producer 3) (tree merge) (infer (tree merge))
collision : Conflict.check unit (slot unit) ≡ invalid
collision = refl
