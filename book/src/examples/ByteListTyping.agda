{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ByteListTyping where

open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import FunctionTerms
open import FunctionTyping using (Context; param; _⊢_∶_; Assigns; substitute; underP)
open import FamilyConstructors using (Result; ready; _>>=_)
open import FunctionNormalization using (Outcome; outcome; accepted; module WithBudget)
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

checked : ∀ x → (x >>= replay) ≡ ready accepted → Σ Signature λ s → context s ⊢ S.adapter ∶ S.claim
checked (ready s) p = s , O.term (WithBudget.replay 6 (context s) S.claim S.adapter) (unpack p)
  where
  unpack : ∀ {v} → ready v ≡ ready accepted → v ≡ accepted
  unpack refl = refl
checked Result.invalid ()
checked Result.unavailable ()
checked Result.unfinished ()

declarations = checked slots verified

-- Leave the constructors and eliminator in place and transport their dependencies.
module Use (s : Signature) (producer : context s ⊢ S.adapter ∶ S.claim)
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
  typed = substitute loaded producer

module Applied = Use (fst declarations) (snd declarations) B.Γ
  (I.images (B.Instance.args 256)) (B.Instance.typedInputs 256)
