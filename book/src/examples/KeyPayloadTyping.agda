{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module KeyPayloadTyping where

open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Unit using (tt)
open import FunctionTerms
open import FunctionConversion using (U; Both; both)
open import FunctionTyping using (Context; Lookup; _⊢_∶_; variable′; apply′)
open import FunctionChecking using (lookup; yes)
open import LocalDefinitions using (dropRaised; expandShift)
open import JointLevelComparison using (left; right)
open import RecordFieldComparison using (done)
open import FamilyConstructors using (ready; mapList)
open import FiniteSums using (Layout; plus; model; module Block)
import FiniteSums as D
open import KeyPayloads using (carrier; value; extend; build; seq; instanceAt; asText; asBytes; point; octet; nil; cons)

-- Use the context returned by declaration checking, including its constructor types.
checked : Σ Context λ Δ → build ≡ done (ready Δ)
checked = _ , refl

Γ = extend (fst checked)

slot : ∀ i {T} {p : Lookup Γ i T} → lookup Γ i ≡ yes (T , p) → Γ ⊢ var i ∶ T
slot i {p = p} _ = variable′ p

formed : ∀ a → Γ ⊢ carrier a ∶ U 0
formed D.single = slot 11 refl
formed (D.double a) = apply′ (slot 9 refl) (formed a)
formed (plus a b) = apply′ (apply′ (slot 6 refl) (formed a)) (formed b)

call : ∀ {Δ A f x} B → Δ ⊢ f ∶ Pi A (ren suc B) → Δ ⊢ x ∶ A → Δ ⊢ App f x ∶ B
call {x = x} B fn arg with apply′ fn arg
... | p rewrite dropRaised x B = p

-- Substituting a second argument leaves the first in scope under the payload binder.
under : ∀ b a → sub (liftS inner (single b)) (ren suc (ren suc a)) ≡ ren suc a
under b a = expandShift (single b) (liftS inner (single b)) (λ _ → refl) (ren suc a)
            ∙ cong (ren suc) (dropRaised b a)

typed : ∀ a (x : Block.Tree (model a)) → Γ ⊢ value a x ∶ carrier a
typed D.single tt = slot 10 refl
typed (D.double a) (left x) = call (carrier (D.double a)) (apply′ (slot 8 refl) (formed a)) (typed a x)
typed (D.double a) (right x) = call (carrier (D.double a)) (apply′ (slot 7 refl) (formed a)) (typed a x)
typed (plus a b) (left x) with apply′ (apply′ (slot 5 refl) (formed a)) (formed b)
... | p rewrite dropRaised (carrier b) (carrier a)
              | under (carrier b) (carrier a) = call (carrier (plus a b)) p (typed a x)
typed (plus a b) (right y) with apply′ (apply′ (slot 4 refl) (formed a)) (formed b)
... | p rewrite under (carrier b) (carrier a) = call (carrier (plus a b)) p (typed b y)

Trees : Layout → Set
Trees a = List (Block.Tree (model a))

sequence : ∀ a → Trees a → Term
sequence a [] = nil (carrier a)
sequence a (x ∷ xs) = cons (carrier a) (value a x) (sequence a xs)

listTyped : ∀ a xs → Γ ⊢ sequence a xs ∶ seq (carrier a)
listTyped a [] = apply′ (slot 2 refl) (formed a)
listTyped a (x ∷ xs) with apply′ (apply′ (slot 1 refl) (formed a)) (typed a x)
... | p rewrite dropRaised (value a x) (carrier a)
              | under (value a x) (carrier a) = call (seq (carrier a)) p (listTyped a xs)

points = plus D.lower D.upper
key = instanceAt 16

textHead : Γ ⊢ instanceAt 15 ∶ Pi (seq point) (ren suc key)
textHead = apply′ (apply′ (apply′ (slot 15 refl) (apply′ (slot 3 refl) (formed points)))
                   (apply′ (slot 3 refl) (formed D.octet))) (slot 0 refl)

byteHead : Γ ⊢ instanceAt 13 ∶ Pi (seq octet) (ren suc key)
byteHead = apply′ (apply′ (apply′ (slot 13 refl) (apply′ (slot 3 refl) (formed points)))
                   (apply′ (slot 3 refl) (formed D.octet))) (slot 0 refl)

textKey : ∀ xs → Γ ⊢ asText (sequence points xs) ∶ key
textKey xs = call key textHead (listTyped points xs)

byteKey : ∀ xs → Γ ⊢ asBytes (sequence D.octet xs) ∶ key
byteKey xs = call key byteHead (listTyped D.octet xs)

module Literals where
  open import Agda.Builtin.Bool using (true)
  open import Agda.Builtin.Nat using (_<_)
  open import Agda.Builtin.Maybe using (just)
  open import OptionWire using (Fin; first; next; Byte)
  open import IntegerConversions using (magnitude)
  open import SequenceLiterals using (module Text; module Bytes)
  open import ScalarRanges using (module Points)
  open Block using (Tree; rank)

  inRange : ∀ {n} (i : Fin n) → (magnitude i < n) ≡ true
  inRange first = refl
  inRange (next i) = inRange i

  byte : (b : Byte) → Σ (Tree (model D.octet)) λ t → rank (model D.octet) t ≡ magnitude b
  byte b = Block.build (model D.octet) (magnitude b) (inRange b)

  textTrees = mapList Points.encode
  byteTrees = mapList (λ b → fst (byte b))

  scalars : ∀ xs → mapList Points.code (textTrees xs) ≡ Text.encode xs
  scalars [] = refl
  scalars (x ∷ xs) = cong₂ _∷_ (Points.exact x) (scalars xs)

  octets : ∀ xs → mapList (rank (model D.octet)) (byteTrees xs) ≡ Bytes.encode xs
  octets [] = refl
  octets (x ∷ xs) = cong₂ _∷_ (snd (byte x)) (octets xs)

  fromText : ∀ ns {xs} → Text.replay ns ≡ just xs →
             Both (Γ ⊢ asText (sequence points (textTrees xs)) ∶ key)
                  (mapList Points.code (textTrees xs) ≡ ns)
  fromText ns {xs} p = both (textKey (textTrees xs)) (scalars xs ∙ Text.exact ns p)

  fromBytes : ∀ ns {xs} → Bytes.replay ns ≡ just xs →
              Both (Γ ⊢ asBytes (sequence D.octet (byteTrees xs)) ∶ key)
                   (mapList (rank (model D.octet)) (byteTrees xs) ≡ ns)
  fromBytes ns {xs} p = both (byteKey (byteTrees xs)) (octets xs ∙ Bytes.exact ns p)
