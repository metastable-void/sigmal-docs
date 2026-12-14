{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ByteListTyping where

open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import FunctionTerms
open import FunctionTyping using (Context; param; _⊢_∶_; Valid; param✓; Assigns; substitute; underP)
open import FamilyConstructors using (Result; ready; _>>=_)
open import FunctionNormalization using (Outcome; outcome; accepted; module WithBudget)
open import FunctionChecking using (module ReplayEvidence)
open ReplayEvidence using (Interface)
open Interface using (resultTerm; contextOK)
import KeyPayloadTyping as K
import SequenceKeys as S
import InterfaceSubstitution as I
import OctetKeys as O
import ByteArguments as B

-- The four declarations come from the generic List interface in binder order.
record Signature : Set where
  constructor entries
  field family nil cons elim : Term
  context = param (param (param (param S.inputs family) nil) cons) elim

collect : Context → Result Signature
collect (param (param (param (param _ f) a) b) e) = ready (entries f a b e)
collect _ = FamilyConstructors.invalid
slots = S.At.context S.inputs 8 (var 10) (var 9) >>= collect

open Signature using (context)
replay : Signature → Result Outcome
replay s = ready (outcome (WithBudget.replay 6 (context s) S.claim S.adapter))
verified : (slots >>= replay) ≡ ready accepted
verified = refl

checked : ∀ x → (x >>= replay) ≡ ready accepted → Σ Signature λ s → Interface (context s) S.claim S.adapter
checked (ready s) p = s , O.evidence (WithBudget.replay 6 (context s) S.claim S.adapter) (unpack p)
  where
  unpack : ∀ {v} → ready v ≡ ready accepted → v ≡ accepted
  unpack refl = refl
checked Result.invalid ()
checked Result.unavailable ()
checked Result.unfinished ()

declarations = checked slots verified

-- Leave the constructors and eliminator in place and transport their dependencies.
module Use (s : Signature) (producer : Interface (context s) S.claim S.adapter)
           (Δ : Context) (σ : Sub) (m : Assigns S.inputs Δ σ) where
  open Signature s using (family; nil; cons; elim)
  σ₁ = liftS inner σ
  σ₂ = liftS inner σ₁
  σ₃ = liftS inner σ₂
  σ₄ = liftS inner σ₃
  dst = param (param (param (param Δ (sub σ family)) (sub σ₁ nil)) (sub σ₂ cons)) (sub σ₃ elim)
  loaded : Assigns (context s) dst σ₄
  loaded = underP elim (underP cons (underP nil (underP family m)))
  typed : dst ⊢ sub σ₄ S.adapter ∶ sub σ₄ S.claim
  typed = substitute loaded (resultTerm producer)

  extend : Valid (context s) → Valid Δ → Valid dst
  extend (param✓ (param✓ (param✓ (param✓ _ f) a) b) e) g =
    let p = underP family m
        q = underP nil p
    in param✓ (param✓ (param✓ (param✓ g (substitute m f)) (substitute p a))
         (substitute q b)) (substitute (underP cons q) e)

module Applied = Use (fst declarations) (snd declarations) B.Γ
  (I.images (B.Instance.args 256)) (B.Instance.typedInputs 256)

initial : Valid B.Γ
initial = param✓ O.clientValid (B.raise 20 O.client {K.Γ} refl (K.slot 0 refl))

valid : Valid Applied.dst
valid = Applied.extend (contextOK (snd declarations)) initial
