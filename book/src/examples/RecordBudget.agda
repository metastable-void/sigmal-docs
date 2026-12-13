{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordBudget where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Nat using (_+_)
open import RawTerms true
open import RawChecking true using
  (module Model; module Using; Judgment; yes; no; module Rules; module Requests; module Persistence)
open Persistence using (Settled; proved; refuted)
open import RecordChecking using (limited; query-stable; module Run)
open import RecordConversion using (Limit)
import RecordConversion as C
import RecordHeads as H
import CanonicalEntries as Order
open import RawConversion true using (Empty)
open import RawTyping true using (module Judgments; atLevel; env; substitute)
open import RawDefinitions true using (expand; In)
open import WellFounded using (reflexive)
open import ReplayBudget using (Eventually; after; padding; mapAt; bothAt)

via : ∀ {P} {x y : Judgment Limit P} → x ≡ y → Settled y → Settled x
via refl done = done

from : ∀ {P : Nat → Set} b → (∀ d → P (b + d)) → Eventually P
from {P} b p = after b λ k le → case (padding le)
  where
    case : ∀ {k} → Σ Nat (λ d → b + d ≡ k) → P k
    case (d , refl) = p d

-- Once each query settles, every finite plan eventually settles too.
module Bounds {Rel} {s : Model.Support Rel} (limited′ : Nat → Using.Conversion Rel s Limit)
  (stable : ∀ b d q → Settled (Using.Requests.query Rel s (limited′ b) q) →
    Using.Requests.query Rel s (limited′ (b + d)) q ≡ Using.Requests.query Rel s (limited′ b) q) where
  open Using.Requests Rel s
  open Using.Persistence Rel s using (on-yes; on-no)

  QueriesFinish : Set
  QueriesFinish = ∀ q → Eventually (λ k → Settled (query (limited′ k) q))

  persists : ∀ b q {j} → query (limited′ b) q ≡ j → Settled j →
             Eventually (λ k → query (limited′ k) q ≡ j)
  persists b q eq done = from b λ d → stable b d q (via eq done) ∙ eq

  -- Only a successful answer supplies an argument to the continuation.
  plans : QueriesFinish → ∀ {P} (p : Plan P) → Eventually (λ k → Settled (run (limited′ k) p))
  plans enough (prove _) = after 0 λ _ _ → proved
  plans enough (refute _) = after 0 λ _ _ → refuted
  plans enough (ask q next needed) with enough q
  ... | after b finishes with query (limited′ b) q in eq | finishes b (reflexive b)
  ...   | yes p | proved = bothAt (persists b q eq proved) (plans enough (next p)) λ k same rest →
        via (on-yes (limited′ k) q next needed p same) rest
  ...   | no absent | refuted = mapAt (persists b q eq refuted) λ k same →
        via (on-no (limited′ k) q next needed absent same) refuted

open Requests
open Bounds limited query-stable public

Ready : ∀ {t} → C.Result t → Set
Ready r = r ≡ C.exhausted → Empty

-- The premise refers to the checker’s own strategy on formed types.
module Reduction {Rel} (expandType : ∀ {Γ T} → Judgments.Valid Rel Γ →
  Judgments.Formed Rel Γ T → Judgments.Formed Rel Γ (sub (expand (env Γ)) T)) where
  open Judgments Rel using (Valid; Formed)

  Halts : Set
  Halts = ∀ {Γ T} → Valid Γ → Formed Γ T → Σ Nat (λ b → Ready (C.run b T))

  expanded : Halts → ∀ {Γ T} → Valid Γ → Formed Γ T →
             Eventually (λ k → Ready (C.run k (sub (expand (env Γ)) T)))
  expanded h {Γ} {T} g a with h g (expandType g a)
  ... | b , done = from b λ d e →
    done (sym (C.extend b d (sub (expand (env Γ)) T) done) ∙ e)

open Reduction {In} (λ { g (atLevel i a) → atLevel i (substitute (H.assignment g) a) }) public

compared : ∀ E T U l r → Ready l → Ready r → Settled (C.compare E T U l r)
compared E T U C.exhausted r a b with a refl
... | ()
compared E T U (C.answer _ _ _) C.exhausted a b with b refl
... | ()
compared E T U (C.answer x _ _) (C.answer y _ _) a b with Order.check x y
... | yes _ = proved
... | no _ = refuted

adapted : ∀ {A B} (f : A → B) (g : B → A) {j} →
          Settled j → Settled (RecordChecking.adapt f g j)
adapted f g proved = proved
adapted f g refuted = refuted

questions : Halts → QueriesFinish
questions h (compareTypes {Γ} {A} {B} g a b) = bothAt (expanded h g a) (expanded h g b)
  λ k → compared (env Γ) A B (C.run k _) (C.run k _)
questions h (exposeRecord on g a) = mapAt (expanded h g a) λ k → H.inspected k g a H.recordType
questions h (exposeSort g a) = mapAt (expanded h g a) λ k done →
  adapted _ _ (H.inspected k g a H.sort done)
questions h (exposeProduct g a) = mapAt (expanded h g a) λ k done →
  adapted _ _ (H.inspected k g a H.arrow done)

replay : Halts → ∀ Γ T t → Eventually (λ k → Settled (Run.replay k Γ T t))
replay h Γ T t = plans (questions h) (Rules.replay Γ T t)

module Example where
  open import RecordReplay using (call; outcome; accepted; two-enough)
  open import RecordTyping using ()
  open RecordTyping.Example using (Γ)

  stays : ∀ {P} b d (p : Plan P) → outcome (run (limited b) p) ≡ accepted →
          outcome (run (limited (b + d)) p) ≡ accepted
  stays b d p e with run (limited b) p in eq | e
  ... | yes _ | refl = cong outcome (RecordChecking.stable b d p (via eq proved) ∙ eq)

  -- This particular input needs no termination premise.
  persists-at-two : ∀ d → outcome (Run.replay (2 + d) Γ (var 1) call) ≡ accepted
  persists-at-two d = stays 2 d (Rules.replay Γ (var 1) call) two-enough
