{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ScalarTyping where

open import FunctionTerms
open import FunctionConversion using (U)
open import FunctionTyping using (Context; param; _⊢_∶_; lambda; product; variable′; hereP; skipP;
                                  weakenP; renameTyped; apply′)
open import ScalarInstall using (Γ; N; _⇒_; natural; number; useCut; raiseArrow; cast)
open import KeyPayloadTyping as K using (call)
open import ResolvedKeyConversion using (up)
open import ScalarTree as T using (decoder; result; assemble; module Node; low; high)

-- Keep the domain and codomain in the same scope under each new binder.
weaken : ∀ {Δ t A V} → Δ ⊢ t ∶ A → param Δ V ⊢ up 1 t ∶ up 1 A
weaken = renameTyped weakenP

arrow : ∀ {Δ A X} → Δ ⊢ A ∶ U 0 → Δ ⊢ X ∶ U 0 → Δ ⊢ A ⇒ X ∶ U 0
arrow a x = product a (weaken x)

liftArrow : ∀ n A X → up n (A ⇒ X) ≡ (up n A ⇒ up n X)
liftArrow zero A X = refl
liftArrow (suc n) A X = cong (ren suc) (liftArrow n A X) ∙ raiseArrow (up n A) (up n X)

callAt : ∀ i A X {Δ f t} → Δ ⊢ f ∶ up i (A ⇒ X) → Δ ⊢ t ∶ up i A → Δ ⊢ App f t ∶ up i X
callAt i A X f = call (up i X) (cast (liftArrow i A X) f)

lowTyped : ∀ {A X l} → Γ ⊢ A ∶ U 0 → Γ ⊢ X ∶ U 0 → Γ ⊢ l ∶ A ⇒ X →
           Γ ⊢ low A X l ∶ result A X
lowTyped {A} {X} a x l =
  lambda (arrow natural a) (weaken (arrow natural x))
    (cast (sym (liftArrow 1 N X))
      (lambda (weaken natural) (weaken (weaken x))
        (callAt 2 A X (weaken (weaken l))
          (callAt 2 N A (variable′ (skipP hereP)) (variable′ hereP)))))

highTyped : ∀ {A B X r d} → Γ ⊢ A ∶ U 0 → Γ ⊢ X ∶ U 0 → Γ ⊢ r ∶ B ⇒ X →
  param (param (param Γ N) (up 1 (decoder A))) (up 2 N) ⊢ d ∶ up 3 (decoder B) →
  Γ ⊢ high A X r d ∶ N ⇒ result A X
highTyped {A} {B} {X} a x r d =
  lambda natural (weaken (arrow (arrow natural a) (arrow natural x)))
    (cast (sym (liftArrow 1 (decoder A) (decoder X)))
      (lambda (weaken (arrow natural a)) (weaken (weaken (arrow natural x)))
        (cast (sym (liftArrow 2 N X))
          (lambda (weaken (weaken natural)) (weaken (weaken (weaken x)))
            (callAt 3 B X (weaken (weaken (weaken r)))
              (callAt 3 N B d (variable′ (skipP (skipP hereP)))))))))

assembleTyped : ∀ {A X h c} → Γ ⊢ X ∶ U 0 → Γ ⊢ h ∶ N ⇒ result A X → Γ ⊢ c ∶ decoder A →
                Γ ⊢ assemble X h c ∶ decoder X
assembleTyped {A} {X} x h c =
  lambda natural (weaken x)
    (callAt 1 N X
      (callAt 1 (decoder A) (decoder X)
        (callAt 1 N (result A X) (weaken h) (variable′ hereP)) (weaken c)) (variable′ hereP))

nodeTyped : ∀ {A B X l r d c} k → Γ ⊢ A ∶ U 0 → Γ ⊢ X ∶ U 0 →
       Γ ⊢ l ∶ A ⇒ X → Γ ⊢ r ∶ B ⇒ X → Γ ⊢ c ∶ decoder A →
       param (param (param Γ N) (up 1 (decoder A))) (up 2 N) ⊢ d ∶ up 3 (decoder B) →
       Γ ⊢ Node.run A X l r d k c ∶ decoder X
nodeTyped {A} {B} {X} k a x l r c d = assembleTyped {A} x
  (call (N ⇒ result A X)
    (useCut (arrow (arrow natural a) (arrow natural x)) (lowTyped a x l) (highTyped a x r d))
    (number k)) c

open import ByteArguments using (raise)
open import FiniteSums using (Layout; double; plus; size; lower; upper) renaming (single to one)
open import KeyPayloads using (carrier)
open import LocalDefinitions using (dropRaised)

-- Reuse the constructors from the checked payload context.
old : ∀ {t A} → K.Γ ⊢ t ∶ A → Γ ⊢ up 14 t ∶ up 14 A
old = raise 14 Γ {K.Γ} refl

formed : ∀ a → Γ ⊢ T.type a ∶ U 0
formed a = old (K.formed a)

bit0 : ∀ a → Γ ⊢ T.bit 8 a ∶ T.type a ⇒ T.type (double a)
bit0 a = cast (liftArrow 14 (carrier a) (carrier (double a)))
              (old (apply′ (K.slot 8 refl) (K.formed a)))

bit1 : ∀ a → Γ ⊢ T.bit 7 a ∶ T.type a ⇒ T.type (double a)
bit1 a = cast (liftArrow 14 (carrier a) (carrier (double a)))
              (old (apply′ (K.slot 7 refl) (K.formed a)))

left : ∀ a b → Γ ⊢ T.side 5 a b ∶ T.type a ⇒ T.type (plus a b)
left a b with apply′ (apply′ (K.slot 5 refl) (K.formed a)) (K.formed b)
... | p rewrite dropRaised (carrier b) (carrier a) | K.under (carrier b) (carrier a) =
  cast (liftArrow 14 (carrier a) (carrier (plus a b))) (old p)

right : ∀ a b → Γ ⊢ T.side 4 a b ∶ T.type b ⇒ T.type (plus a b)
right a b with apply′ (apply′ (K.slot 4 refl) (K.formed a)) (K.formed b)
... | p rewrite K.under (carrier b) (carrier a) =
  cast (liftArrow 14 (carrier b) (carrier (plus a b))) (old p)

Typed : Layout → Set
Typed a = Γ ⊢ T.build a ∶ decoder (T.type a)

sumTyped : ∀ a b k → Typed a → Typed b →
           Γ ⊢ T.Sum.run a b k (T.build a) (T.build b) ∶ decoder (T.type (plus a b))
sumTyped a b k f g = nodeTyped k (formed a) (formed (plus a b)) (left a b) (right a b) f
  (weaken (weaken (weaken g)))

typed : ∀ a → Typed a
typed one = lambda natural (weaken (formed one)) (weaken (old (K.slot 10 refl)))
typed (double a) = nodeTyped (size a) (formed a) (formed (double a)) (bit0 a) (bit1 a)
                        (typed a) (variable′ (skipP hereP))
typed (plus a b) = sumTyped a b (size a) (typed a) (typed b)

converter : Γ ⊢ T.convert ∶ decoder (T.type K.points)
converter = sumTyped lower upper 0xE000 (typed lower) (typed upper)

open import SequenceLiterals using (Scalar) renaming (number to code)
open import ScalarRanges using (module Points)
open import NumericKeys using (numeral)

input : ∀ (s : Scalar) → Γ ⊢ App T.convert (numeral (code s)) ∶ T.type K.points
input s = call (T.type K.points) converter (number (code s))

output : ∀ (s : Scalar) → Γ ⊢ T.literal K.points (Points.encode s) ∶ T.type K.points
output s = old (K.typed K.points (Points.encode s))

-- The two tags have the same argument type. Typing alone cannot check their order.
module Swapped (a : Layout) where
  module Bad = Node (T.type a) (T.type (double a)) (T.bit 7 a) (T.bit 8 a)
                    (var 1) (size a) (T.build a)

  stillTyped : Γ ⊢ Bad.run ∶ decoder (T.type (double a))
  stillTyped = nodeTyped (size a) (formed a) (formed (double a)) (bit1 a) (bit0 a)
                         (typed a) (variable′ (skipP hereP))
