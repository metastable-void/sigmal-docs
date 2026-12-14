{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ScalarPayload where

open import Agda.Builtin.Maybe using (just)
open import Agda.Builtin.Sigma using (_,_)
open import FamilyConstructors using (ready)
open import FunctionTerms
open import FunctionConversion using (U; Both)
open import FunctionTyping using (_⊢_∶_; lambda; variable′; hereP; skipP)
open import LocalDefinitions using (dropRaised)
open import KeyPayloadTyping using (points)
open import ScalarInstall using (Γ; cast; _⇒_)
open import ResolvedKeyConversion using (up)
open import ByteArguments using (raise)
open import ScalarTyping using (liftArrow; callAt; weaken; formed; converter; output)
open import ScalarTree as T using (_↝_; _then_; along; argument; beta)
open import ScalarRanges using (module Points)
open import SequenceLiterals using (Scalar) renaming (number to code)
open import ScalarApplication using (module For)
open import NumericKeys using (numeral)
open import ScalarValidity using (flag; yes; module Unicode)
import ScalarWitness as W

module Connect (test : Term) (ok : Γ ⊢ test ∶ ScalarInstall.N ⇒ flag)
  (accept : ∀ s → Both (W.TypeReplay (W.H (App test (numeral (code s)))) (W.H yes))
                     (W.Δ ⊢ var 0 ∶ W.H yes))
  (convert : Term) (checks : Γ ⊢ convert ∶ ScalarInstall.N ⇒ T.type points)
  (computes : ∀ s → App convert (numeral (code s)) ↝ T.literal points (Points.encode s)) where
  open For test ok accept using (module I; literal; num; proof; Evidence; apply; build; project; branch)
  open I using (client; S; N; read; reader; arm)

  X = up 5 (T.type points)
  tree = up 5 convert
  encode = Lam S (ren suc X) (App (ren suc tree) (App (ren suc read) (var 0)))

  target : Scalar → Term
  target s = up 5 (T.literal points (Points.encode s))

  builder : client ⊢ tree ∶ N ⇒ X
  builder = cast (liftArrow 5 ScalarInstall.N (T.type points)) (raise 5 client refl checks)

  typed : client ⊢ encode ∶ S ⇒ X
  typed = lambda (variable′ (skipP (skipP hereP))) (weaken (raise 5 client refl (formed points)))
    (callAt 1 N X (weaken builder) (callAt 1 S N (weaken reader) (variable′ hereP)))

  -- Both sides of the Make step occur as the argument of the same tree builder.
  input : ∀ s → Evidence (App encode (literal s)) X
  input s = apply {B = X} typed (build s)

  before : ∀ s → Evidence (App tree (App read (literal s))) X
  before s = apply {B = X} builder (project s)

  after : ∀ s → Evidence (App tree (App (App arm (num (code s))) proof)) X
  after s = apply {B = X} builder (branch s)

  result : ∀ s → client ⊢ target s ∶ X
  result s = raise 5 client refl (output s)

  start : ∀ t → App encode t ↝ App tree (App read t)
  start t = along beta (cong₂ App (dropRaised t tree) (cong (λ f → App f t) (dropRaised t read)))

  middle : ∀ s → I.equation (num (code s)) proof ≡
    ready (just (App read (literal s) , App (App arm (num (code s))) proof))
  middle s = I.step (num (code s)) proof

  -- After the checked Make step the two beta contractions return the original number.
  finish : ∀ s → App tree (App (App arm (num (code s))) proof) ↝ target s
  finish s = argument (I.returns (num (code s)) proof) then
    W.weaken (W.weaken (W.weaken (W.weaken (W.weaken (computes s)))))

module Public = Connect Unicode.test Unicode.typed W.accept T.convert converter T.correct
