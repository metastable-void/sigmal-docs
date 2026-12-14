{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ScalarWitness where

open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import Agda.Builtin.Maybe using (nothing)
open import FunctionTerms
open import FunctionConversion using (U; Empty; Both; both)
open import FunctionTyping using (param; _⊢_∶_; variable′; hereP; skipP; apply′)
open import FunctionBinders using (bind; result)
open import FunctionNormalization using (outcome; rejected; module WithBudget)
open import ClosedSymbols using (Key)
open import FamilyConstructors using (ready)
open import RecordFieldComparison using (done)
open import FamilyComparison using (module Declarations)
open import FirstLabels using (module Initial)
open import IntegerProfile using (spell)
open import ResolvedKeyConversion using (up)
open import NumericKeys using (numeral)
open import KeyPayloadTyping using (call)
open import ScalarInstall using (Γ; number)
open import ScalarPreservation using (_↝_; preserves; steps)
import ScalarTree as Tree
import ScalarBranch as B
open import ScalarValidity using (flag; yes; no; accepts; rejects; module Unicode)
open import SequenceLiterals using (readScalar) renaming (number to code)
open import OctetKeys using (term)
open import ByteArguments using (raise)

open Declarations (Key Empty)
open Using (λ a b → Initial.K.answer (Initial.K.equal a b))

label : Σ (Key Empty) λ k → Initial.label (spell "Yes") ≡ done k
label = _ , refl

-- Bool is the index. The sole result fixes it to the checked True constructor.
family = bind flag (result (U 0))
yesType = App (var 0) (ren suc yes)
holds = coreDecl family 0 (keyed (fst label) (result yesType) ∷ [])
Δ = param (param Γ (Pi flag (U 0))) yesType

declared : contextAfter 6 Γ (holds ∷ []) ≡ ready Δ
declared = refl

H : Term → Term
H b = App (var 1) (up 2 b)

formed : ∀ {b} → Γ ⊢ b ∶ flag → Δ ⊢ H b ∶ U 0
formed p = apply′ (variable′ (skipP hereP)) (raise 2 Δ {Γ} refl p)

witness : Δ ⊢ var 0 ∶ H yes
witness = term (WithBudget.replay 6 Δ (H yes) (var 0)) refl

wrong : outcome (WithBudget.replay 6 Δ (H no) (var 0)) ≡ rejected
wrong = refl

test : Nat → Term
test n = App Unicode.test (numeral n)

initial : ∀ n → Γ ⊢ test n ∶ flag
initial n = call flag Unicode.typed (number n)

-- Replay a checked computation in the argument of this particular family.
data TypeReplay : Term → Term → Set where
  underHolds : ∀ {u v} → Γ ⊢ u ∶ flag → u ↝ v → TypeReplay (H u) (H v)

types : ∀ {A B} → TypeReplay A B → Both (Δ ⊢ A ∶ U 0) (Δ ⊢ B ∶ U 0)
types (underHolds a p) = both (formed a) (formed (preserves p a))

-- The two new bindings are Holds and Yes. Neither takes part in the computation.
weaken : ∀ {u v} → Tree._↝_ u v → Tree._↝_ (ren suc u) (ren suc v)
weaken (Tree.atZero δ {r} p)
  rewrite renSub suc δ (λ i → ren suc (δ i)) (λ _ → refl) (B.Fold.call B.Fold.z)
        | renSub suc δ (λ i → ren suc (δ i)) (λ _ → refl) r =
  Tree.atZero (λ i → ren suc (δ i)) p
weaken (Tree.atNext δ {r} p)
  rewrite renSub suc δ (λ i → ren suc (δ i)) (λ _ → refl) (B.Fold.call B.Fold.s)
        | renSub suc δ (λ i → ren suc (δ i)) (λ _ → refl) r =
  Tree.atNext (λ i → ren suc (δ i)) p
weaken (Tree.beta {t = t} {n}) = Tree.along Tree.beta (sym (renSingle suc t n))
weaken (Tree.head p) = Tree.head (weaken p)
weaken (Tree.argument p) = Tree.argument (weaken p)
weaken (Tree._then_ p q) = Tree._then_ (weaken p) (weaken q)

reduction : ∀ {A B} → TypeReplay A B → Tree._↝_ A B
reduction (underHolds _ p) = Tree.argument (weaken (weaken (steps p)))

accept : ∀ s → Both (TypeReplay (H (test (code s))) (H yes)) (Δ ⊢ var 0 ∶ H yes)
accept s = both (underHolds (initial (code s)) (accepts s)) witness

reject : ∀ n → readScalar n ≡ nothing →
         Both (TypeReplay (H (test n)) (H no)) (outcome (WithBudget.replay 6 Δ (H no) (var 0)) ≡ rejected)
reject n p = both (underHolds (initial n) (rejects n p)) wrong
