{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ScalarApplication where

open import FunctionTerms
open import FunctionConversion using (U; Both; both)
open import FunctionTyping using (Valid; _⊢_∶_; Assigns; variable′; skipP; hereP; assignParam)
open import FunctionNormalization using (module WithBudget)
open import InterfaceSubstitution using (images; emptyAssignment)
open import ResolvedKeyConversion using (up; base)
open import ScalarInstall using (Γ; N; _⇒_; natural; number)
open import NumericKeys using (numeral)
open import ByteArguments using (raise)
open import ScalarValidity using (flag; formed; yes; module Unicode)
open import SequenceLiterals using (Scalar) renaming (number to code)
import ScalarConstructor as C
import ScalarInstance
import ScalarWitness as W
import ScalarTree as T

module For (test : Term) (ok : Γ ⊢ test ∶ N ⇒ flag)
  (accept : ∀ s → Both (W.TypeReplay (W.H (App test (numeral (code s)))) (W.H yes))
                     (W.Δ ⊢ var 0 ∶ W.H yes)) where
  -- The predicate was checked before either helper family entered scope.
  δ = images (up 2 test ∷ var 1 ∷ up 2 flag ∷ up 2 N ∷ [])
  inputs : Assigns C.inputs W.Δ δ
  inputs =
    let n = assignParam {A = U 0} emptyAssignment (raise 2 W.Δ refl natural)
        b = assignParam {A = U 0} n (raise 2 W.Δ refl formed)
        h = assignParam {A = Pi (var 0) (U 0)} b (variable′ (skipP hereP))
    in assignParam {A = Pi (var 2) (var 2)} h (raise 2 W.Δ refl ok)

  module I = ScalarInstance.Install δ inputs
  open I using (client; S; read; arm; make; required)

  valid : Valid client
  valid = I.valid (base (WithBudget.replay 6 W.Δ (W.H yes) (var 0)) refl)

  num : Nat → Term
  num n = up 5 (numeral n)

  typed : ∀ n → client ⊢ num n ∶ I.N
  typed n = raise 5 client refl (number n)

  proof = var 3
  literal : Scalar → Term
  literal s = make (num (code s)) proof

  -- The predicate, numeral and family on the path are the ones in Make's domain.
  domain : ∀ n → required (num n) ≡ up 3 (W.H (App test (numeral n)))
  domain n = refl

  formedTypes : ∀ {A B} → W.TypeReplay A B → Both (client ⊢ up 3 A ∶ U 0) (client ⊢ up 3 B ∶ U 0)
  formedTypes p with W.types p
  ... | both a b = both (raise 3 client refl a) (raise 3 client refl b)

  steps : ∀ {A B} → W.TypeReplay A B → T._↝_ (up 3 A) (up 3 B)
  steps p = W.weaken (W.weaken (W.weaken (W.reduction p)))

  -- Only the argument needs an extra conversion. Its entire function spine
  -- already checks in this client, where the eliminator occupies slot zero.
  data Evidence : Term → Term → Set where
    converted : ∀ {t A B} → W.TypeReplay A B →
      Both (client ⊢ up 3 A ∶ U 0) (client ⊢ up 3 B ∶ U 0) →
      client ⊢ t ∶ up 3 B → Evidence t (up 3 A)
    apply : ∀ {f x A B} → client ⊢ f ∶ Pi A (ren suc B) → Evidence x A → Evidence (App f x) B

  witness : ∀ s → Evidence proof (required (num (code s)))
  witness s with accept s
  ... | both p y = converted p (formedTypes p) (raise 3 client refl y)

  build : ∀ s → Evidence (literal s) S
  build s = apply {B = S} (I.head (typed (code s))) (witness s)

  project : ∀ s → Evidence (App read (literal s)) I.N
  project s = apply {B = I.N} I.reader (build s)

  branch : ∀ s → Evidence (App (App arm (num (code s))) proof) I.N
  branch s = apply {B = I.N} (I.method (typed (code s))) (witness s)

module UnicodeScalar = For Unicode.test Unicode.typed W.accept
