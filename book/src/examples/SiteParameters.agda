{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module SiteParameters where

open import Agda.Builtin.Bool using (Bool; true; false)
open import FunctionTerms using (Nat; suc; List; []; _∷_; Term; var; Pi; App; ren; _≡_; refl; cong; sym; _∙_)
open import FunctionTyping using (Context; param)
open import FunctionConversion using (U; Empty)
open import FunctionBinders using (Header; bind; result)
open import FunctionChecking using (Decide; yes; no)
open import FunctionNormalization using (natEq; absurd; Outcome; outcome; accepted; rejected; module WithBudget)
open import FirstLabels using (module Initial)
open import RecordFieldComparison using (Attempt; andThen; done)
open import ClosedSymbols using (Key; text; natural; bytes; local; module Compare; sequenceEqual)
open import SequenceLiterals using (module Text; module Bytes)
open import FamilyComparison using (module Declarations; convertTypes)
import FamilyConstructors as F

-- A recursor checked before linking may already have used exhaustiveness.
module Enumeration where
  data Before : Set where a : Before
  data After : Set where old new : After

  only : ∀ x → x ≡ a
  only a = refl

  cannotExtend : (∀ x → x ≡ old) → Empty
  cannotExtend law with law new
  ... | ()

-- Count and Sequence have already checked in the empty context.
module Carrier where
  open Declarations (Key Empty)
  open Using (λ a b → Initial.K.answer (Initial.K.equal a b))

  -- The three parameters are the carriers of validated text, bytes and sites.
  header = bind (U 0) (bind (U 0) (bind (U 0) (result (U 0))))
  at : Nat → Nat → Nat → Nat → Term
  at h t b l = App (App (App (var h) (var t)) (var b)) (var l)

  -- A field sees s, b, t, self, C, E, Sequence, S, Z, Count, nearest first.
  fieldOf : Nat → Header
  fieldOf i = bind (var i) (result (at 4 3 2 1))

  -- These closed text labels are T, N, B and L.
  build : Attempt (F.Result Context)
  build = andThen Initial.bootstrap λ prefix →
          andThen (Initial.label (text (84 ∷ []))) λ t →
          andThen (Initial.label (text (78 ∷ []))) λ n →
          andThen (Initial.label (text (66 ∷ []))) λ b →
          andThen (Initial.label (text (76 ∷ []))) λ l →
    done (F._>>=_ prefix λ Δ → contextAfter 0 Δ (coreDecl header 3
      (keyed t (fieldOf 2) ∷ keyed n (fieldOf 9) ∷ keyed b (fieldOf 1) ∷ keyed l (fieldOf 0) ∷ []) ∷ []))

  -- After the family and its four constructors, assume t b s : U 0 and x y : s.
  extend : Context → Context
  extend Δ = param (param (param (param (param Δ (U 0)) (U 0)) (U 0)) (var 0)) (var 1)

  -- The slots now hold y, x, s, b, t, L, B, N, T, Key, C, E, Sequence, S, Z, Count.
  checkAt : Nat → Term → Attempt (F.Result Outcome)
  checkAt sites a = andThen build (λ r → done (F._>>=_ r (λ Δ →
    F.ready (outcome (WithBudget.replay 0 (extend Δ) (at 9 4 3 sites) a)))))

  check = checkAt 2

  inject : Nat → Nat → Term
  inject which arg = App (at which 4 3 2) (var arg)

  fromFirst : check (inject 5 1) ≡ done (F.ready accepted)
  fromFirst = refl

  fromSecond : check (inject 5 0) ≡ done (F.ready accepted)
  fromSecond = refl

  numericZero : check (inject 7 14) ≡ done (F.ready accepted)
  numericZero = refl

  noSiteFromZero : check (inject 5 14) ≡ done (F.ready rejected)
  noSiteFromZero = refl

  -- A number works at a different instance, where Count is the site type.
  raw = App (at 5 4 3 15) (var 14)

  numericSite : checkAt 15 raw ≡ done (F.ready accepted)
  numericSite = refl

  wrongInstance : check raw ≡ done (F.ready rejected)
  wrongInstance = refl

  -- Extend the context with D : Key t b s → U 0, then compare D at two brands.
  compareBrands : Nat → Nat → Attempt (F.Result Bool)
  compareBrands i j = andThen build (λ r → done (F._>>=_ r λ Δ →
    convertTypes 0 (param (extend Δ) (Pi (at 9 4 3 2) (U 0))) (brand i) (brand j)))
    where
    brand : Nat → Term
    brand k = App (var 0) (ren suc (inject 5 k))

  alias : compareBrands 1 1 ≡ done (F.ready true)
  alias = refl

  otherAlias : compareBrands 0 0 ≡ done (F.ready true)
  otherAlias = refl

  distinct : compareBrands 1 0 ≡ done (F.ready false)
  distinct = refl

-- A linker can renumber verified sites, but it must preserve old comparisons.
rename : ∀ {L R : Set} → (L → R) → Key L → Key R
rename _ (text x) = text x
rename _ (natural n) = natural n
rename _ (bytes x) = bytes x
rename move (local i) = local (move i)

Injective : ∀ {L R : Set} → (L → R) → Set
Injective move = ∀ {x y} → move x ≡ move y → x ≡ y

module Linking {L R : Set} (l : (x y : L) → Decide (x ≡ y))
               (r : (x y : R) → Decide (x ≡ y)) (move : L → R) where
  module A = Compare l
  module B = Compare r

  Preserves = ∀ x y → A.answer (A.equal x y) ≡ B.answer (B.equal (rename move x) (rename move y))

  necessary : Preserves → Injective move
  necessary p {x} {y} e with l x y | r (move x) (move y) | p (local x) (local y)
  ... | yes eq | _ | _ = eq
  ... | no _ | yes _ | ()
  ... | no _ | no different | _ = absurd (different e)

  sufficient : Injective move → Preserves
  sufficient inj (local x) (local y) with l x y | r (move x) (move y)
  ... | yes _ | yes _ = refl
  ... | no _ | no _ = refl
  ... | yes eq | no different = absurd (different (cong move eq))
  ... | no different | yes eq = absurd (different (inj eq))
  sufficient _ (text x) (text y) with sequenceEqual Text.encode Text.replay Text.roundTrip x y
  ... | yes _ = refl
  ... | no _ = refl
  sufficient _ (bytes x) (bytes y) with sequenceEqual Bytes.encode Bytes.replay Bytes.roundTrip x y
  ... | yes _ = refl
  ... | no _ = refl
  sufficient _ (natural x) (natural y) with natEq x y
  ... | yes _ = refl
  ... | no _ = refl
  sufficient _ (text _) (natural _) = refl
  sufficient _ (text _) (bytes _) = refl
  sufficient _ (text _) (local _) = refl
  sufficient _ (natural _) (text _) = refl
  sufficient _ (natural _) (bytes _) = refl
  sufficient _ (natural _) (local _) = refl
  sufficient _ (bytes _) (text _) = refl
  sufficient _ (bytes _) (natural _) = refl
  sufficient _ (bytes _) (local _) = refl
  sufficient _ (local _) (text _) = refl
  sufficient _ (local _) (natural _) = refl
  sufficient _ (local _) (bytes _) = refl

-- Compare one computation over L with the same computation after adding a site.
module Origin {L : Set} (same : (x y : L) → Decide (x ≡ y)) where
  open import Agda.Builtin.Maybe using (Maybe; just; nothing)
  open import RecordKeyReplay using (Member; here; later)
  open F using (mapList)

  private
    moveOne : L → L → Maybe L
    moveOne s x with same s x
    ... | yes _ = nothing
    ... | no _ = just x

    faithful : ∀ s → Injective (moveOne s)
    faithful s {x} {y} p with same s x | same s y | p
    ... | yes refl | yes refl | _ = refl
    ... | yes _ | no _ | ()
    ... | no _ | yes _ | ()
    ... | no _ | no _ | refl = refl

    key : Maybe L → Key (Maybe L)
    key = local

    different : ∀ s → key (just s) ≡ key (moveOne s s) → Empty
    different s p with same s s | p
    ... | yes _ | ()
    ... | no neq | _ = neq refl

    changes : ∀ s xs → (mapList just xs ≡ mapList (moveOne s) xs → Empty) → Member s xs
    changes s [] apart = absurd (apart refl)
    changes s (x ∷ xs) apart with same s x
    ... | yes refl = here
    ... | no _ = later (changes s xs (λ p → apart (cong (just x ∷_) p)))

  used : (before : List L → Key L) (after : List (Maybe L) → Key (Maybe L)) →
         (∀ f → Injective f → ∀ xs → after (mapList f xs) ≡ rename f (before xs)) →
         ∀ xs s → before xs ≡ local s → Member s xs
  used before after coherent xs s h = changes s xs λ e → different s
    (sym (at just (λ { refl → refl })) ∙ (cong after e ∙ at (moveOne s) (faithful s)))
    where
    at : ∀ f → Injective f → after (mapList f xs) ≡ local (f s)
    at f inj = coherent f inj xs ∙ cong (rename f) h

-- Return the repeated site if the list starts with two equal sites.
-- Both equality procedures are inputs. No equality between functions is used.
module Choice where
  open F using (mapList)

  choose : ∀ {L : Set} → ((x y : L) → Decide (x ≡ y)) → List L → Key L
  choose eq [] = natural 0
  choose eq (x ∷ []) = natural 0
  choose eq (x ∷ y ∷ xs) with eq x y
  ... | yes _ = local x
  ... | no _ = natural 0

  follows : ∀ {L R : Set} (l : (x y : L) → Decide (x ≡ y)) (r : (x y : R) → Decide (x ≡ y)) →
            ∀ f → Injective f → ∀ xs → choose r (mapList f xs) ≡ rename f (choose l xs)
  follows l r f inj [] = refl
  follows l r f inj (x ∷ []) = refl
  follows l r f inj (x ∷ y ∷ xs) with l x y | r (f x) (f y)
  ... | yes _ | yes _ = refl
  ... | no _ | no _ = refl
  ... | yes eq | no different = absurd (different (cong f eq))
  ... | no different | yes eq = absurd (different (inj eq))

-- Permutations of the current sites alone cannot detect this constant result.
module Singleton where
  open Enumeration using (Before; a)
  open import Agda.Builtin.Maybe using (Maybe)
  open F using (mapList)

  fixed : List Before → Key Before
  fixed _ = local a

  sameSize : ∀ (f : Before → Before) xs → fixed (mapList f xs) ≡ rename f (fixed xs)
  sameSize f xs with f a
  ... | a = refl

  noExtension : (g : List (Maybe Before) → Key (Maybe Before)) →
                (∀ f → Injective f → ∀ xs → g (mapList f xs) ≡ rename f (fixed xs)) → Empty
  noExtension g law with Origin.used (λ { a a → yes refl }) fixed g law [] a refl
  ... | ()
