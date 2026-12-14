{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ScalarInstall where

open import Agda.Builtin.Sigma using (fst)
open import FunctionTerms
open import FunctionTyping using (Context; param; variable′; hereP; skipP; _⊢_∶_; Assigns;
                           apply′; assignParam; substitute)
open import FunctionConversion using (U)
open import FunctionNormalization using (module WithBudget)
open import FamilyConstructors using (ready; _>>=_)
open import ResolvedKeyConversion using (up)
open import NumberDeclarations using (natKey)
open import OctetKeys using (obtain; term; get; present)
import InterfaceSubstitution as I
import NullaryProfile as P
import NumericKeys as M
import ScalarBranch as B

-- Both contexts end in the family, Zero and S. The Sym slot depends on the prefix.
numbers : Context → Nat → Context
numbers Δ i = param (param (param Δ (Pi (var i) (U 0)))
  (Pi (var (suc i)) (App (var 1) (var 0))))
  (Pi (var (suc (suc i))) (Pi (App (var 2) (var 0)) (App (var 3) (var 1))))

-- Name the signature once and compare it with the numeric key checker's output.
nat = App (var 2) M.targetBrand
z = App (var 1) M.targetBrand
s = App (var 0) M.targetBrand
method = Pi (up 2 nat) (Pi (App (var 2) (var 0)) (App (var 3) (App (up 4 s) (var 1))))
elim = Pi (Pi nat (U 0)) (Pi (App (var 0) (up 1 z))
         (Pi method (Pi (up 3 nat) (App (var 3) (var 0)))))
Γ = param (numbers (fst M.prefix) 5) elim

signature : M.At.context (fst M.prefix) M.targetBrand ≡ ready Γ
signature = refl

N = App (var 3) (up 10 natKey)

client = B.R.prepare >>= B.Client.instantiate >>= λ c → ready (B.Client.Instance.context c)
src = get client

built : present client ≡ ready I.passes
built = refl

_⇒_ : Term → Term → Term
A ⇒ B = Pi A (ren suc B)
infixr 6 _⇒_

inputs = var 1 ∷ var 2 ∷ var 3 ∷ up 10 natKey ∷ var 9 ∷ []
minimal = numbers P.source 1
installation = I.assignment 6 minimal Γ inputs

checked : I.verdict installation ≡ I.passes
checked = refl

σ : Term → Term → Term → Sub
σ T x g = I.images (var 0 ∷ g ∷ x ∷ T ∷ inputs)

packed : Assigns minimal Γ (I.images inputs)
packed = obtain installation checked

brand : Γ ⊢ up 10 natKey ∶ var 9
brand = Assigns.typed packed (skipP (skipP (skipP hereP)))

natural : Γ ⊢ N ∶ U 0
natural = apply′ (Assigns.typed packed (skipP (skipP hereP))) brand

number : ∀ n → Γ ⊢ M.numeral n ∶ N
number zero = apply′ (Assigns.typed packed (skipP hereP)) brand
number (suc n) = apply′ (apply′ (Assigns.typed packed hereP) brand) (number n)

lastType : Context → Term
lastType (param _ e) = e
lastType _ = var 0

-- The generated eliminator occupies slot zero. Supply the remaining eight
-- entries in the original context of cut, including the two branch arguments.
load : ∀ {T x g} → Γ ⊢ T ∶ U 0 → Γ ⊢ x ∶ T → Γ ⊢ g ∶ N ⇒ T → Assigns src Γ (σ T x g)
load {T} {x} {g} a b f =
  let l = assignParam {A = U 0} packed a
      m = assignParam {A = var 0} l b
      n = assignParam {A = Pi (up 2 B.A) (var 2)} m f
  in assignParam {A = lastType src} n (variable′ hereP)

source : src ⊢ B.cut ∶ B.claim
source = term (WithBudget.replay 8 src B.claim B.cut) refl

raiseArrow : ∀ A D → ren suc (A ⇒ D) ≡ (ren suc A ⇒ ren suc D)
raiseArrow A D = cong (Pi (ren suc A)) (renWeaken suc D)

cast : ∀ {Δ t T D} → T ≡ D → Δ ⊢ t ∶ T → Δ ⊢ t ∶ D
cast refl p = p

useCut : ∀ {T x g} → Γ ⊢ T ∶ U 0 → Γ ⊢ x ∶ T → Γ ⊢ g ∶ N ⇒ T →
         Γ ⊢ sub (σ T x g) B.cut ∶ N ⇒ N ⇒ T
useCut {T} {x} {g} a b f =
  cast (cong (Pi N) (sym (raiseArrow N T)))
    (substitute {σ = σ T x g} (load a b f) source)
