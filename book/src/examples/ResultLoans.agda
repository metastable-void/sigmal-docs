{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ResultLoans where

open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import FunctionTerms using (Nat; List; []; _∷_; _≡_; refl; cong; sym; _∙_)
open import FunctionChecking using (yes; no)
open import FunctionConversion using (Both; both; Empty)
open import FunctionNormalization using (natEq; absurd)
open import RecordKeyReplay using (Member; here; later)
open import ErrorContinuation using (Result; ok; err)

Key = Result ⊤ ⊤

key : ∀ {A E} → Result A E → Key
key (ok _) = ok tt
key (err _) = err tt

applies : Maybe Key → Maybe Key → Bool
applies nothing _ = true
applies _ nothing = true
applies (just (ok _)) (just (ok _)) = true
applies (just (err _)) (just (err _)) = true
applies _ _ = false

unknown : ∀ g → applies g nothing ≡ true
unknown nothing = refl
unknown (just _) = refl

-- Index by resolved binding. Unknown constructors leave every loan possible.
Valuation = Nat → Maybe Key

set : Valuation → Nat → Maybe Key → Valuation
set σ x k h with natEq h x
... | yes _ = k
... | no _ = σ h

-- Details include the source, range, access and release condition.
module Check (Details : Set) where
  data Loan : Set where
    held : Nat → Maybe Key → Details → Loan

  keep : Bool → Loan → List Loan → List Loan
  keep true l ls = l ∷ ls
  keep false _ ls = ls

  -- Only for the proof. Interpret every guard and forget it.
  active : Valuation → List Loan → List Loan
  active σ [] = []
  active σ (held h g d ∷ ls) = keep (applies g (σ h)) (held h nothing d) (active σ ls)

  -- Forgetting constructor evidence can only add possible loans.
  forget : ∀ σ τ → (∀ h k → τ h ≡ just k → σ h ≡ just k) →
           ∀ ls {l} → Member l (active σ ls) → Member l (active τ ls)
  forget σ τ more (held h g d ∷ ls) p with τ h in e
  ... | just k rewrite more h k e with applies g (just k) | p
  ...   | true | here = here
  ...   | true | later q = later (forget σ τ more ls q)
  ...   | false | q = forget σ τ more ls q
  forget σ τ more (held h g d ∷ ls) p | nothing rewrite unknown g with applies g (σ h) | p
  ...   | true | here = here
  ...   | true | later q = later (forget σ τ more ls q)
  ...   | false | q = later (forget σ τ more ls q)

  -- The two checked outcomes may contain the same loan or many loans.
  attach : Nat → Maybe Key → List Details → List Loan → List Loan
  attach r g [] ls = ls
  attach r g (d ∷ ds) ls = held r g d ∷ attach r g ds ls

  publish : Nat → List Details → List Details → List Loan → List Loan
  publish r good bad ls = attach r (just (ok tt)) good (attach r (just (err tt)) bad ls)

  promised : ∀ {A E} → Result A E → List Details → List Details → List Details
  promised (ok _) good bad = good
  promised (err _) good bad = bad

  private
    attached : ∀ σ r g ds ls → applies g (σ r) ≡ true →
               active σ (attach r g ds ls) ≡ attach r nothing ds (active σ ls)
    attached σ r g [] ls e = refl
    attached σ r g (d ∷ ds) ls e rewrite e | attached σ r g ds ls e = refl

    omitted : ∀ σ r g ds ls → applies g (σ r) ≡ false →
              active σ (attach r g ds ls) ≡ active σ ls
    omitted σ r g [] ls e = refl
    omitted σ r g (d ∷ ds) ls e rewrite e = omitted σ r g ds ls e

  returned : ∀ {A E} σ r (v : Result A E) good bad ls → σ r ≡ just (key v) →
             active σ (publish r good bad ls) ≡ attach r nothing (promised v good bad) (active σ ls)
  returned σ r (ok _) good bad ls e =
    attached σ r (just (ok tt)) good (attach r (just (err tt)) bad ls) (cong (applies (just (ok tt))) e)
    ∙ cong (attach r nothing good) (omitted σ r (just (err tt)) bad ls (cong (applies (just (err tt))) e))
  returned σ r (err _) good bad ls e =
    omitted σ r (just (ok tt)) good (attach r (just (err tt)) bad ls) (cong (applies (just (ok tt))) e)
    ∙ attached σ r (just (err tt)) bad ls (cong (applies (just (err tt))) e)

  Fresh : Nat → List Loan → Set
  Fresh x [] = ⊤
  Fresh x (held h _ _ ∷ ls) = Both (h ≡ x → Empty) (Fresh x ls)

  to : Nat → Nat → Nat → Nat
  to r x h with natEq h r
  ... | yes _ = x
  ... | no _ = h

  move : Nat → Nat → List Loan → List Loan
  move r x [] = []
  move r x (held h g d ∷ ls) = held (to r x h) g d ∷ move r x ls

  refine : Nat → Key → List Loan → List Loan
  refine x k [] = []
  refine x k (held h g d ∷ ls) with natEq h x
  ... | yes _ = keep (applies g (just k)) (held h nothing d) (refine x k ls)
  ... | no _ = held h g d ∷ refine x k ls

  -- Observe the constructor on the payload binding only for this proof step.
  refined : ∀ σ x k ls → active σ (refine x k ls) ≡ active (set σ x (just k)) ls
  refined σ x k [] = refl
  refined σ x k (held h g d ∷ ls) with natEq h x
  ... | no _ = cong (keep (applies g (σ h)) (held h nothing d)) (refined σ x k ls)
  ... | yes _ with applies g (just k)
  ...   | false = refined σ x k ls
  ...   | true = cong (held h nothing d ∷_) (refined σ x k ls)

  private
    transferred : ∀ σ r x h → (h ≡ x → Empty) → set σ x (σ r) (to r x h) ≡ σ h
    transferred σ r x h fresh with natEq h r
    ... | yes refl with natEq x x
    ...   | yes _ = refl
    ...   | no neq = absurd (neq refl)
    transferred σ r x h fresh | no _ with natEq h x
    ... | yes eq = absurd (fresh eq)
    ... | no _ = refl

  saved : ∀ σ r x ls → Fresh x ls →
          active (set σ x (σ r)) (move r x ls) ≡ move r x (active σ ls)
  saved σ r x [] _ = refl
  saved σ r x (held h g d ∷ ls) (both fresh rest)
    rewrite transferred σ r x h fresh | saved σ r x ls rest with applies g (σ h)
  ... | true = refl
  ... | false = refl

  -- Compare the two readings of the same current loan list.
  consume : ∀ σ r x k ls → Fresh x ls → σ r ≡ just k →
            active σ (refine x k (move r x ls)) ≡ move r x (active σ ls)
  consume σ r x k ls fresh e =
    refined σ x k (move r x ls) ∙
    (cong (λ c → active (set σ x c) (move r x ls)) (sym e) ∙ saved σ r x ls fresh)

  -- The caller can ignore every remaining condition and still cover this exit.
  retained : ∀ σ r x k ls → Fresh x ls → σ r ≡ just k →
             ∀ {l} → Member l (move r x (active σ ls)) →
                     Member l (active (λ _ → nothing) (refine x k (move r x ls)))
  retained σ r x k ls fresh e {l} p rewrite sym (consume σ r x k ls fresh e) =
    forget σ (λ _ → nothing) (λ _ _ ()) (refine x k (move r x ls)) p

-- Reusing binding 1 would drop its live Err loan on entry to binding 0's Ok arm.
module Collision where
  open Check Nat
  σ : Valuation
  σ 0 = just (ok tt)
  σ _ = just (err tt)

  loans = held 0 (just (ok tt)) 7 ∷ held 1 (just (err tt)) 9 ∷ []

  before : move 0 1 (active σ loans) ≡ held 1 nothing 7 ∷ held 1 nothing 9 ∷ []
  before = refl

  after : active σ (refine 1 (ok tt) (move 0 1 loans)) ≡ held 1 nothing 7 ∷ []
  after = refl
