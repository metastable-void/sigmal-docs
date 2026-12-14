{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordKeyPayloads where

open import Agda.Builtin.Bool using (true)
open import RawTerms true
open import RawConversion true
open import RawDefinitions true
open import RawTyping true
open import ClosedSymbols using (Key)
open import OptionWire using (Fin)
open import KeyPayloadTyping using (key)
open import TargetEmbedding using (embed)
open import FunctionEmbedding using (context; reflectIn)
import FunctionEmbedding as E
import ResolvedKeyConversion as K

-- The last argument of each key constructor is its payload.
domain : ∀ {Γ f x B} → Γ ⊢ App f x ∶ B → Term
domain (apply′ {A} _ _) = A
domain (convert p _ _) = domain p

module Projection (k : Nat) where
  row : Term → Term
  row A = RCons on k A (RNil on)

  receive : Term → Term → Term
  receive A x = Get on k (Rec on (k ∷ []) (row A) (x ▹ end))

  projectValue : ∀ A x → receive A x ⇒ x
  projectValue A x = projectβ (first refl none) (stay x ▸ done)

  projectTyped : ∀ {Γ x A} → Valid Γ → Γ ⊢ x ∶ A → Γ ⊢ receive A x ∶ A
  projectTyped g p with typeFormed g p
  ... | atLevel _ a =
    let r = column none a emptyRow
    in get′ r (literal′ r (table′ r) (raw equal) (λ m → m)
      (value (first refl none) p complete)) head

  call : ∀ {Γ f x B} → Γ ⊢ App f x ∶ B → Term
  call {f = f} {x} p = App f (receive (domain p) x)

  -- Restore the original result type even when it depends on the argument.
  result : ∀ {Γ f x B} (g : Valid Γ) (p : Γ ⊢ App f x ∶ B) → Γ ⊢ call p ∶ B
  result g p@(apply′ {A} {B} {a = x} f a) with typeFormed g p
  ... | atLevel _ b = convert (apply′ f (projectTyped g a)) b
    (raw (step (singleStep (stay B) (projectValue A x))))
  result g (convert p b e) = convert (result g p) b e

  reduced : ∀ {Γ f x B} (p : Γ ⊢ App f x ∶ B) → In (env Γ) (call p) (App f x)
  reduced {f = f} {x} p = raw (step (keep (stay f ▸ projectValue (domain p) x ▸ done)))

module Keys (n : Nat) where
  Γ = context (K.ctx n)
  Sym = embed (K.up n key)

  read : Nat → Key (Fin n) → Term
  read k a = Projection.call k (E.typed (K.typed n a))

  checked : ∀ k a → Γ ⊢ read k a ∶ Sym
  checked k a = Projection.result k (E.valid (K.valid n)) (E.typed (K.typed n a))

  computes : ∀ k a → In (env Γ) (read k a) (embed (K.Read.term n a))
  computes k a = Projection.reduced k (E.typed (K.typed n a))

  reflect : ∀ k j a b → In (env Γ) (read k a) (read j b) → a ≡ b
  reflect k j a b p = K.reflect n a b (reflectIn (K.ctx n) _ _
    (trans (reverse (computes k a)) (trans p (computes j b))))

  preserve : ∀ k j a b → a ≡ b → In (env Γ) (read k a) (read j b)
  preserve k j a .a refl = trans (computes k a) (reverse (computes j a))

module Example where
  open import ClosedSymbols using (text; bytes)
  open Keys 0

  t b : Key (Fin 0)
  t = text []
  b = bytes []

  differentFields : In (env Γ) (read 10 t) (read 20 t)
  differentFields = preserve 10 20 t t refl

  differentTags : In (env Γ) (read 10 t) (read 10 b) → Empty
  differentTags p = apart (reflect 10 10 t b p)
    where
    apart : t ≡ b → Empty
    apart ()
