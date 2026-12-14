{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ScalarAssignments where

open import FunctionTerms
open import FunctionTyping using (_⊢_∶_; Assigns; variable′; hereP; param; substitute;
                                 skipP; lambda; renameTyped; weakenP)
open import FunctionConversion using (U; Both; both)
open import Agda.Builtin.Unit using (⊤; tt)
open import ScalarSteps
open import ScalarInstall using (Γ; N; _⇒_; cast; raiseArrow;
                                 load; σ; useCut; number; natural)
open import ResolvedKeyConversion using (up)
import ScalarBranch as B
open import LocalDefinitions using (expandShift)
open import KeyPayloadTyping using (call)
open import ScalarTyping using (callAt; arrow; weaken)
import ScalarTree as Tree

subArrow : ∀ δ A D → sub δ (A ⇒ D) ≡ (sub δ A ⇒ sub δ D)
subArrow δ A D = cong (Pi (sub δ A)) (expandShift δ (liftS inner δ) (λ _ → refl) D)

module Check (T x g : Term) (formed : Γ ⊢ T ∶ U 0) (a : Γ ⊢ x ∶ T) (f : Γ ⊢ g ∶ N ⇒ T) where
  δ = σ T x g
  first = load formed a f

  atIndex : ∀ n → Γ ⊢ sub δ (C.numeral n) ∶ N
  atIndex n rewrite Tree.At.numeralAt T x g n = number n

  result = N ⇒ T

  outerMethod : Γ ⊢ sub δ (B.step (var 1)) ∶ N ⇒ result ⇒ result
  outerMethod = cast (subArrow δ B.N (B.F ⇒ B.F) ∙ cong (N ⇒_) (subArrow δ B.F B.F))
                     (substitute first method)

  inside : ∀ k → Γ ⊢ sub δ (C.after (C.numeral k)) ∶ N ⇒ T ⇒ T
  inside k = cast (cong (Pi N) (sym (raiseArrow T T)))
    (lambda natural (arrow (weaken formed) (weaken formed))
      (lambda (weaken formed) (weaken (weaken formed))
        (callAt 2 N T lifted (variable′ (skipP hereP)))))
    where
      t = App B.cut (C.numeral k)
      h = call result (useCut formed a f) (atIndex k)
      shift : sub (liftS inner (liftS inner δ)) (up 2 t) ≡ up 2 (sub δ t)
      shift = expandShift (liftS inner δ) (liftS inner (liftS inner δ)) (λ _ → refl) (up 1 t) ∙
              cong (ren suc) (expandShift δ (liftS inner δ) (λ _ → refl) t)
      lifted : param (param Γ N) (up 1 T) ⊢ sub (liftS inner (liftS inner δ)) (up 2 t) ∶ up 2 result
      lifted rewrite shift = weaken (weaken h)

  -- Each actual substitution must check in the exact context of its constructor step.
  Safe : ∀ {v w} → C._↝_ v w → Set
  Safe (C.atZero A b h _) = Assigns Δ Γ (images (sub δ A) (sub δ b) (sub δ h) (sub δ B.Z))
  Safe (C.atNext A b h p _) = Assigns Δ Γ (images (sub δ A) (sub δ b) (sub δ h) (sub δ p))
  Safe C.beta = ⊤
  Safe (C.head q) = Safe q
  Safe (C._then_ p q) = Both (Safe p) (Safe q)

  outerStep : ∀ n → Assigns Δ Γ (images result g (sub δ (B.step (var 1))) (sub δ (C.numeral n)))
  outerStep n = install (arrow natural formed) f outerMethod (atIndex n)

  innerStep : ∀ k n → Assigns Δ Γ (images T x (sub δ (C.after (C.numeral k))) (sub δ (C.numeral n)))
  innerStep k n = install formed a (inside k) (atIndex n)

  along : ∀ {a b c} (p : C._↝_ a b) (e : b ≡ c) → Safe p → Safe (C.along p e)
  along p refl q = q

  descends : ∀ k n → Safe (C.both (C.numeral k) (C.numeral n))
  descends k n = both (both (outerStep k) (both tt tt))
    (both (innerStep k n) (both tt (along (C.beta {B.X} {var 4} {body} {r}) eq tt)))
    where
      u = C.numeral k
      v = C.numeral n
      r = App (B.fold 0 B.X (var 2) (C.after u)) v
      body = sub (liftS inner (single v)) (App (up 2 (App B.cut u)) (var 1))
      eq = cong₂ App (C.restore (App B.cut u) v r) (LocalDefinitions.dropRaised r v)

  checked : ∀ k n → Safe (C.computes k n)
  checked zero n = outerStep zero
  checked (suc k) zero = both (both (outerStep k) (both tt tt)) (innerStep k zero)
  checked (suc k) (suc n) = both (descends k n) (checked k n)
