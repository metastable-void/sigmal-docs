{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ByteArguments where

open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (_,_)
open import FunctionTerms
open import FunctionConversion using (U)
open import FunctionTyping using (Context; param; local; Lookup; Assigns; _⊢_∶_; variable′;
   hereP; assignParam; renameTyped; weakenP; weakenD; apply′)
open import FunctionChecking using (lookup; Position; Decide; yes; no)
open import FunctionNormalization using (outcome; accepted; module WithBudget)
open import NumberDeclarations using (natKey)
open import KeyPayloads using (instanceAt; octet; seq; nil)
open import KeyPayloadTyping as K using (slot; formed; points; key; byteHead)
open import ResolvedKeyConversion using (up; siteHead)
import FiniteSums as D
import InterfaceSubstitution as I
import SequenceKeys as S
import FinEncoding as F
import OctetKeys as O

-- Weaken the key constructors through the intervening declarations.
before : Nat → Context → Maybe Context
before zero Δ = just Δ
before (suc n) FunctionTyping.nil = nothing
before (suc n) (param Δ A) = before n Δ
before (suc n) (local Δ A x) = before n Δ

raise : ∀ n Δ {Ω t A} → before n Δ ≡ just Ω → Ω ⊢ t ∶ A → Δ ⊢ up n t ∶ up n A
raise zero Δ refl p = p
raise (suc n) (param Δ A) eq p = renameTyped weakenP (raise n Δ eq p)
raise (suc n) (local Δ A x) eq p = renameTyped weakenD (raise n Δ eq p)

-- The List site follows the Fin declarations.
Γ = param O.client (var 20)
old : ∀ {t A} → K.Γ ⊢ t ∶ A → Γ ⊢ up 21 t ∶ up 21 A
old = raise 21 Γ refl

z : O.prefix ⊢ O.zeroInPrefix ∶ var 2
z = O.term (WithBudget.replay 8 O.prefix (var 2) O.zeroInPrefix) O.checkedZero

atZero : O.client ⊢ O.zeroNat ∶ var 6
atZero = raise 4 O.client {O.prefix} refl z

succN = App (var 3) (up 12 natKey)
succClaim = Pi (var 2) (var 3)
acceptedStep : outcome (WithBudget.replay 8 O.prefix succClaim succN) ≡ accepted
acceptedStep = refl
succTerm : O.prefix ⊢ succN ∶ succClaim
succTerm = O.term (WithBudget.replay 8 O.prefix succClaim succN) acceptedStep
nextN : O.client ⊢ up 4 succN ∶ up 4 succClaim
nextN = raise 4 O.client {O.prefix} refl succTerm

acceptedBrand : outcome (WithBudget.replay 8 O.prefix (var 11) O.brand) ≡ accepted
acceptedBrand = refl
brandTerm : O.prefix ⊢ O.brand ∶ var 11
brandTerm = O.term (WithBudget.replay 8 O.prefix (var 11) O.brand) acceptedBrand
finBrand : O.client ⊢ up 4 O.brand ∶ var 15
finBrand = raise 4 O.client {O.prefix} refl brandTerm

module Counting (Δ : Context) (δ : Sub) (z : Term)
  (base : Δ ⊢ z ∶ var 6) (step : Δ ⊢ δ 7 ∶ Pi (var 6) (var 7)) where
  numeral = F.Calculation.numeral δ z
  number : ∀ n → Δ ⊢ numeral n ∶ var 6
  number zero = base
  number (suc n) = apply′ step (number n)

module N = Counting O.client O.σ O.zeroNat atZero nextN

-- Read the family slot with the actual Nat and Sym aliases.
found : ∀ {Δ i} → Decide (Position Δ i) → Maybe Term
found (yes (A , _)) = just A
found (no _) = nothing

witness : ∀ {Δ i A} (p : Decide (Position Δ i)) → found p ≡ just A → Lookup Δ i A
witness (yes (A , p)) refl = p
witness (no _) ()

familyClaim = Pi (var 15) (Pi (var 7) (U 0))
ok : found (lookup O.client 3) ≡ just familyClaim
ok = refl
family : O.client ⊢ var 3 ∶ familyClaim
family = variable′ (witness (lookup O.client 3) ok)

fin : Nat → Term
fin n = App (App (var 3) (up 4 O.brand)) (N.numeral n)
bounded : ∀ n → O.client ⊢ fin n ∶ U 0
bounded n = apply′ (apply′ family finBrand) (N.number n)

brand = App (up 21 (instanceAt 12)) (var 0)
values : Term → Term → List Term
values element encode = up 21 (instanceAt 13) ∷ up 21 (App (var 1) octet) ∷ up 21 (nil octet) ∷
         up 21 (seq octet) ∷ encode ∷ up 21 octet ∷ element ∷ brand ∷ up 21 key ∷ []

-- Supply all nine dependencies in declaration order.
inputs : ∀ {A f} → Γ ⊢ A ∶ U 0 → Γ ⊢ f ∶ Pi A (up 22 octet) → Assigns S.inputs Γ (I.images (values A f))
inputs a member =
  let p = formed D.octet
      q = apply′ (slot 3 refl) p
      sym = apply′ (apply′ (apply′ (slot 16 refl) (apply′ (slot 3 refl) (formed points))) q) (slot 0 refl)
  in assignParam (assignParam (assignParam (assignParam (assignParam (assignParam
          (assignParam (assignParam (assignParam I.emptyAssignment (old sym))
          (apply′ (old (siteHead 0)) (variable′ hereP))) a)
          (old p)) member) (old q))
          (old (apply′ (slot 2 refl) p))) (old (apply′ (slot 1 refl) p))) (old byteHead)

module At (g : Term) (proof : O.client ⊢ g ∶ sub O.σ F.claim) where
  encode : Nat → Term
  encode n = App g (N.numeral n)

  encoder : ∀ n → O.client ⊢ encode n ∶ Pi (fin n) (up 21 octet)
  encoder n = apply′ proof (N.number n)

  publicType : ∀ n → Γ ⊢ up 1 (fin n) ∶ U 0
  publicType n = renameTyped (weakenP {Γ = O.client} {A = var 20}) (bounded n)

  publicEncoder : ∀ n → Γ ⊢ up 1 (encode n) ∶ Pi (up 1 (fin n)) (up 22 octet)
  publicEncoder n = renameTyped (weakenP {Γ = O.client} {A = var 20}) (encoder n)

  args : Nat → List Term
  args n = values (up 1 (fin n)) (up 1 (encode n))
  typedInputs : ∀ n → Assigns S.inputs Γ (I.images (args n))
  typedInputs n = inputs {up 1 (fin n)} {up 1 (encode n)} (publicType n) (publicEncoder n)

module Instance = At (sub O.σ F.fold) O.installed
