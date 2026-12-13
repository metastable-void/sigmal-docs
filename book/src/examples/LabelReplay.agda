{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module LabelReplay where

open import Agda.Builtin.Bool using (true; false; Bool)
open import RawTerms true
open import RawConversion true using (U)
open import RawTyping true using (Context; nil; param; local; env)
open import RawChecking true using (module Using)
open import RawEquality true using (Decide; yes; no)
open import NestedTyping using (atLevel)
open import NestedApplications using (In)
open import NestedChecking using (byKey)
open Using.ReplayEvidence In byKey using (Interface; checked)
open import RecordDecisions using (replay)
open import FieldLabels
open import LabelConversion using (context; module Under)
open import LabelTyping using (module Change)

preserve : ∀ f → Injective f → ∀ {Γ A t} → Interface Γ A t →
           Interface (context f Γ) (Source.term f A) (Source.term f t)
preserve f inj (checked g (atLevel i a) p) = checked (valid g) (atLevel i (typed a)) (typed p)
  where open Change f inj

verdict : ∀ {P} → Decide P → Bool
verdict (yes _) = true
verdict (no _) = false

same : ∀ {P Q} → (P → Q) → (Q → P) → (a : Decide P) (b : Decide Q) → verdict a ≡ verdict b
same to from (yes _) (yes _) = refl
same to from (no _) (no _) = refl
same to from (yes x) (no n) with n (to x)
... | ()
same to from (no n) (yes x) with n (from x)
... | ()

Inverse : Labels → Labels → Set
Inverse f g = ∀ i → g (f i) ≡ i

injective : ∀ f g → Inverse f g → Injective f
injective f g law {i} {j} eq = sym (law i) ∙ (cong g eq ∙ law j)

module Return (f g : Labels) (law : Inverse f g) where
  module F = Source f
  module G = Source g

  mutual
    term : ∀ t → G.term (F.term t) ≡ t
    term (var i) = refl
    term (U i) = refl
    term (node (constant _) end) = refl
    term (Pi A B) rewrite term A | term B = refl
    term (Lam A B t) rewrite term A | term B | term t = refl
    term (App t x) rewrite term t | term x = refl
    term (Let A v t) rewrite term A | term v | term t = refl
    term (RNil on) = refl
    term (RCons on k A B) rewrite law k | term A | term B = refl
    term (Get on k t) rewrite law k | term t = refl
    term (Rec on ks A xs) rewrite term A = entries ks xs (λ js → Rec on js A)

    entries : ∀ ks xs (build : ∀ js → Fields (slots js) → Term) →
              build (keys g (keys f ks)) (G.entries (keys f ks) (F.entries ks xs)) ≡ build ks xs
    entries [] end build = refl
    entries (k ∷ ks) (x ▹ xs) build rewrite law k | term x =
      entries ks xs (λ js ys → build (k ∷ js) (x ▹ ys))

  restore : ∀ Γ → context g (context f Γ) ≡ Γ
  restore nil = refl
  restore (param Γ A) rewrite restore Γ | term A = refl
  restore (local Γ A x) rewrite restore Γ | term A | term x = refl

module Renumber (f g : Labels) (back : Inverse f g) (forth : Inverse g f) where
  open Source f using (term)
  module Undo = Return f g back
  forward = injective f g back
  inverse = injective g f forth

  reflect : ∀ Γ A t → Interface (context f Γ) (term A) (term t) → Interface Γ A t
  reflect Γ A t p with preserve g inverse p
  ... | q rewrite Undo.restore Γ | Undo.term A | Undo.term t = q

  reflectConversion : ∀ Γ t u → In (env (context f Γ)) (term t) (term u) → In (env Γ) t u
  reflectConversion Γ t u eq with Under.preserves g inverse (context f Γ) {term t} {term u} eq
  ... | p rewrite Undo.restore Γ | Undo.term t | Undo.term u = p

  unchanged : ∀ Γ A t → verdict (replay Γ A t) ≡ verdict (replay (context f Γ) (term A) (term t))
  unchanged Γ A t = same (preserve f forward) (reflect Γ A t)
    (replay Γ A t) (replay (context f Γ) (term A) (term t))

module Test where
  open import NestedReplay using (crossed)
  open import NestedExamples using (Δ)
  open import CompareDeclarations using (module Cases)
  open Cases using (original)
  open import DeclarationCode using (mark; Code)
  open import LabelConversion using () renaming (module Change to Maps)

  swap : Labels
  swap zero = 1
  swap 1 = 0
  swap (suc (suc n)) = suc (suc n)

  twice : Inverse swap swap
  twice zero = refl
  twice 1 = refl
  twice (suc (suc n)) = refl

  open Renumber swap swap twice twice
  open Source swap using (term)

  -- Exchanging field labels 0 and 1 leaves variable indices alone.
  call : verdict (replay (context swap Δ) (Pi (var 2) (var 2)) (term crossed)) ≡ true
  call = refl
  wrong : verdict (replay (context swap Δ) (Pi (var 1) (var 3)) (term crossed)) ≡ false
  wrong = refl

  tag : Code (RCons on 0 (U 0) (RNil on)) (mark (0 ∷ []) (U 0 ▹ end)) →
        Code (RCons on 1 (U 0) (RNil on)) (mark (1 ∷ []) (U 0 ▹ end))
  tag = Maps.code swap forward

  -- Collapsing the two labels makes an otherwise valid declaration repeat a field.
  distinct : verdict (replay nil (U 1) original) ≡ true
  distinct = refl
  collision : verdict (replay nil (U 1) (Source.term (λ _ → 0) original)) ≡ false
  collision = refl
