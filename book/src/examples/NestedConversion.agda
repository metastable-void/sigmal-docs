{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module NestedConversion where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import RawTerms true
open import RawConversion true using (Both; both; Empty; Steps; stop; _then_; U;
  One; ordinarySteps; fromSteps; piSteps) renaming (product to parts)
open import RawExchange true using (Converts; Permutes; meet-up-to-order; via; sufficient; components; levels;
  follows; backwards; reduces)
open import RawDefinitions true using (expand; Env)
open import RawTyping true using (_⊢_∶_; Valid; env; atLevel; module Judgments)
open import DeclarationCode using (Code; unique; plain; product; sort; _∷′_) renaming (empty to end′)
open DeclarationCode.Image using (image; correct)
open import DeclarationSteps using (forward; reflect)
open import CheckedCodes using (module Encoding)
open import RecordConversion using (Limit; unfinished; Result; answer; exhausted; run; still; Normal)
import RecordConversion as C
import CanonicalEntries as Order
open import RecordBudget using (Halts; Ready; expanded)
open import ReplayBudget using (Eventually; bothAt)
open import RawChecking true using (module Persistence)
open Persistence using (Settled; proved; refuted)
open import RawEquality true using (Judgment; yes; no; incomplete)
open import Agda.Builtin.Nat using (_+_)

-- A conversion zigzag between codes can leave the image. Both forward
-- reductions to the meeting point stay in it.
data Meets (t u : Term) : Set where
  join : ∀ {x y a b} → Steps t x → Code x a → Permutes a b → Code y b → Steps u y → Meets t u

push : ∀ {x y a} → Code x a → Steps x y → Σ Term (λ b → Both (Code y b) (Steps a b))
push c stop = _ , both c stop
push c (p then ps) with forward c p
... | _ , both d q with push d ps
...   | _ , both e qs = _ , both e (q then qs)

pull : ∀ {x a b} → Code x a → Steps a b → Σ Term (λ y → Both (Steps x y) (Code y b))
pull c stop = _ , both stop c
pull c (p then ps) with reflect c p
... | _ , both q d with pull d ps
...   | _ , both qs e = _ , both (q then qs) e

toCodes : ∀ {t u a b} → Code t a → Code u b → Meets t u → Converts a b
toCodes c d (join ps e p f qs) with push c ps | push d qs
... | _ , both e′ l | _ , both f′ r rewrite unique e′ e | unique f′ f = sufficient (via l p r)

fromCodes : ∀ {t u a b} → Code t a → Code u b → Converts a b → Meets t u
fromCodes c d eq with meet-up-to-order eq
... | via ps p qs with pull c ps | pull d qs
...   | _ , both l e | _ , both r f = join l e p f r

universeLevels : ∀ {i j} → Meets (U i) (U j) → i ≡ j
universeLevels h = levels (toCodes (plain sort end′) (plain sort end′) h)

productParts : ∀ {A B C D} → Meets (Pi A B) (Pi C D) → Both (Meets A C) (Meets B D)
productParts (join l e p f r) with piSteps l | piSteps r
... | parts a b | parts c d with e | f
...   | plain product (i ∷′ j ∷′ end′) | plain product (k ∷′ m ∷′ end′) with components p
...     | both h g = both (join a i h k c) (join b j g m d)

-- Codes need no typing or termination theorem. At a normal source
-- endpoint every path out of its code ends at that same code.
fixed : ∀ {t a b} → Code t a → Normal One t → Steps a b → b ≡ a
fixed c n ps with pull c ps
... | _ , both qs d rewrite still n (ordinarySteps qs) = unique d c

required : ∀ {t u x y a b i j} → Code t i → Code u j → Steps i a → Steps j b →
           Code x a → Code y b → Normal One x → Normal One y → Meets t u → Permutes a b
required c d l r e f n m p with meet-up-to-order
  (follows (backwards (reduces (fromSteps l))) (follows (toCodes c d p) (reduces (fromSteps r))))
... | via ps h qs rewrite fixed e n ps | fixed f m qs = h

-- Align the proof of reduction with the code computed from its endpoint.
atImage : ∀ {t x a} → Code t a → Steps t x →
          Σ (Code x (image x)) (λ _ → Steps a (image x))
atImage c ps with push c ps
... | _ , both e p rewrite correct e = e , p

-- Inspect only the two normal forms before choosing a verdict. Computing
-- the evidence for that verdict can force the entire typing derivation.
finish : ∀ {t u a b} → Code t a → Code u b → Result t → Result u → Judgment Limit (Meets t u)
finish c d exhausted _ = incomplete unfinished
finish c d (answer _ _ _) exhausted = incomplete unfinished
finish c d (answer x ps n) (answer y qs m) with Order.check (image x) (image y)
... | yes h = yes (join ps (fst (atImage c ps)) h (fst (atImage d qs)) qs)
... | no h = no λ p →
  let l = atImage c ps
      r = atImage d qs
  in h (required c d (snd l) (snd r) (fst l) (fst r) n m p)

module Compare {C : Env → Term → Term → Set} {Γ t u T V} (g : Judgments.Valid C Γ)
  (x : Judgments._⊢_∶_ C Γ t T) (y : Judgments._⊢_∶_ C Γ u V) where
  left = sub (expand (env Γ)) t
  right = sub (expand (env Γ)) u
  c = snd (Encoding.expandedTerm C g x)
  d = snd (Encoding.expandedTerm C g y)

  check : Nat → Judgment Limit (Meets left right)
  check n = finish c d (run n left) (run n right)

  persists : ∀ n k → Settled (check n) → check (n + k) ≡ check n
  persists n k ok = cong₂ (finish c d)
    (C.extend n k left (ready {r = run n right} ok))
    (C.extend n k right (ready′ {l = run n left} ok))
    where
      ready : ∀ {l r} → Settled (finish c d l r) → Ready l
      ready {exhausted} ()
      ready {answer _ _ _} _ ()
      ready′ : ∀ {l r} → Settled (finish c d l r) → Ready r
      ready′ {exhausted} ()
      ready′ {answer _ _ _} {exhausted} ()
      ready′ {answer _ _ _} {answer _ _ _} _ ()

  complete : ∀ n → Ready (run n left) → Ready (run n right) → Settled (check n)
  complete n l r with run n left | run n right
  ... | exhausted | _ with l refl
  ...   | ()
  complete n l r | answer _ _ _ | exhausted with r refl
  ...   | ()
  complete n l r | answer x ps _ | answer y qs _ with Order.check (image x) (image y)
  ...   | yes _ = proved
  ...   | no _ = refuted

settles : Halts → ∀ {Γ t u i j} (g : Valid Γ) (x : Γ ⊢ t ∶ U i) (y : Γ ⊢ u ∶ U j) →
          Eventually (λ n → Settled (Compare.check g x y n))
settles h g x y = bothAt (expanded h g (atLevel _ x)) (expanded h g (atLevel _ y))
                         (Compare.complete g x y)
