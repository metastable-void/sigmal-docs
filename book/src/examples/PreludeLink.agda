{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module PreludeLink where

open import Agda.Builtin.Maybe using (just)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Nat using (_+_)
open import FunctionTerms
open import FunctionConversion using (U; variableHead; both; Empty; _≈_; back)
open import FunctionTyping using (Context; nil; param; local; Renames; Valid; liftP; liftD;
  param✓; local✓; renameTyped; _⊢_∶_; env; Assigns; underP; assignParam; substitute; apply′;
  hereP; variable′; skipP; skipD; universe′; product; unique)
open import FunctionChecking using (module ReplayEvidence)
open import FunctionNormalization using (module WithBudget; absurd)
open import LocalDefinitions using (In; newest; unfold; expanded; localPiInjective; asRenaming; pastDef)
open import FamilyBranches using (one; identity)
open import ByteArguments using (before; raise)
open import ResolvedKeyConversion using (up; sameVariable)
open import KeyPayloadConversion using (two; three) renaming (one to unary)
open import NeutralConversion using (argument; lastArgument; decompose)
open import KeyedElimination using (extend)
open import PreludeReplay using (schema; arrow)
open import RecordLiteralChecking using (project; Projection)
open import RecordFieldComparison using (Attempt; done; andThen)
import PreludeDeclarations as P
import CStringFamily as C
import NumericKeys as N
import ByteArguments as B
import OctetKeys as O

-- Weaken a reference past k newer entries, including local definitions.
across : ∀ {Γ Δ ρ A v} → Renames Γ Δ ρ → Renames Γ (local Δ A v) (λ i → suc (ρ i))
Renames.position (across {ρ = ρ} r) {A = A} p
  rewrite sym (renRen suc ρ (λ i → suc (ρ i)) (λ _ → refl) A) = skipD (Renames.position r p)
Renames.body (across {ρ = ρ} r) {v = v} p
  rewrite sym (renRen suc ρ (λ i → suc (ρ i)) (λ _ → refl) v) = pastDef (Renames.body r p)

include : ∀ k Γ {Δ} → before k Γ ≡ just Δ → Renames Δ Γ (λ i → k + i)
include zero Γ refl = identity
include (suc k) (param Γ A) eq = one (include k Γ eq)
include (suc k) (local Γ A v) eq = across (include k Γ eq)

assignment : ∀ {Γ Δ ρ} → Renames Γ Δ ρ → Assigns Γ Δ (λ i → var (ρ i))
Assigns.typed (assignment {ρ = ρ} r) {A = A} p rewrite asRenaming ρ A = variable′ (Renames.position r p)
Assigns.equations (assignment {ρ = ρ} r) {v = v} p rewrite asRenaming ρ v = unfold (Renames.body r p)

-- Extend a renaming through all bindings after the shared context.
module Append {base left : Context} {ρ : Ren} (r : Renames base left ρ) where
  move : Nat → Ren
  move zero = ρ
  move (suc k) = liftR inner (move k)

  target : Nat → Context → Context
  target zero Γ = left
  target (suc k) nil = nil
  target (suc k) (param Γ A) = param (target k Γ) (ren (move k) A)
  target (suc k) (local Γ A v) = local (target k Γ) (ren (move k) A) (ren (move k) v)

  preserves : ∀ k Γ → before k Γ ≡ just base → Renames Γ (target k Γ) (move k)
  preserves zero Γ refl = r
  preserves (suc k) (param Γ A) eq = liftP A (preserves k Γ eq)
  preserves (suc k) (local Γ A v) eq = liftD A v (preserves k Γ eq)

  valid : ∀ k Γ → before k Γ ≡ just base → Valid left → Valid Γ → Valid (target k Γ)
  valid zero Γ eq g h = g
  valid (suc k) (param Γ A) eq g (param✓ h p) =
    param✓ (valid k Γ eq g h) (renameTyped (preserves k Γ eq) p)
  valid (suc k) (local Γ A v) eq g (local✓ h p q) =
    local✓ (valid k Γ eq g h) (renameTyped (preserves k Γ eq) p) (renameTyped (preserves k Γ eq) q)

numbers = fst P.numberContext

-- After Nat.S the numeric context adds ten entries and the string context adds twelve.
common : Σ Context λ Γ → before 10 numbers ≡ just Γ
common = _ , refl

shared : before 12 C.Standard.Δ ≡ just (fst common)
shared = refl

module Join = Append (include 10 numbers (snd common))
target = Join.target 12 C.Standard.Δ
move = Join.move 12
preserves = Join.preserves 12 C.Standard.Δ shared

checked : Valid numbers
checked = ReplayEvidence.Interface.contextOK (O.evidence (WithBudget.replay 6 numbers (U 1) (U 0)) refl)

valid : Valid target
valid = Join.valid 12 C.Standard.Δ shared checked C.Standard.valid

literal : ∀ s → target ⊢ ren move (C.encode s) ∶ ren move C.Standard.A
literal s = renameTyped preserves (C.typed s)

-- The byte library's alias still unfolds to the prelude's Nat.
alias : In (env target) (var 11) (ren (λ i → 21 + i) P.nat)
alias = unfold (Renames.body (include 11 target {local numbers (U 0) (up 9 P.nat)} refl) newest)

count : Nat → Term
count n = ren move (up 5 (B.N.numeral n))

sameNumeral : ∀ n → count n ≡ ren (λ i → 21 + i) (N.numeral n)
sameNumeral zero = refl
sameNumeral (suc n) = cong (App (ren move (up 5 (O.σ 7)))) (sameNumeral n)

-- Fin, Nat.S and Nat.Zero now occupy slots 8, 22 and 23.
bound : Nat → Term
bound n = ren move (up 5 (B.fin n))

zeroNotStep : ∀ {i j b c t} → App (var i) b ≈ App (App (var j) c) t → Empty
zeroNotStep {i} {j} e with decompose (unary i) (two j) e
... | argument () _

sameNumber : ∀ n m → In (env target) (count n) (count m) → n ≡ m
sameNumber zero zero _ = refl
sameNumber zero (suc m) e = absurd (zeroNotStep (expanded e))
sameNumber (suc n) zero e = absurd (zeroNotStep (back (expanded e)))
sameNumber (suc n) (suc m) e = cong suc (sameNumber n m (lastArgument (unary 22) (unary 22) e))

sameBound : ∀ n m → In (env target) (bound n) (bound m) → n ≡ m
sameBound n m e = sameNumber n m (lastArgument (unary 8) (unary 8) e)

samePayload : ∀ n m → In (env target) (ren move (C.Install.moreAt n)) (ren move (C.Install.moreAt m)) → n ≡ m
samePayload n m e = sameBound n m (domain e)
  where
    domain : ∀ {Γ A B C D} → In Γ (Pi A B) (Pi C D) → In Γ A C
    domain p with localPiInjective p
    ... | both d _ = d

-- Supply CString and keep Text, ByteString and their key constructors open.
carrier = ren move C.Standard.A
formed : target ⊢ carrier ∶ U 0
formed = apply′ (variable′ (skipP (skipP hereP)))
  (renameTyped preserves (raise 3 C.Standard.Δ {C.Γ} refl C.designated))

-- Text and ByteString precede both functions. Sym starts at slot 30.
inputs = extend target (U 0 ∷ U 0 ∷ arrow 1 32 ∷ arrow 1 33 ∷ [])
lift = liftS inner
σ = lift (lift (consSub (up 2 carrier) (lift (lift (λ i → var (12 + i))))))

supply : Assigns (P.inputs numbers) inputs σ
supply = underP (arrow 2 22) (underP (arrow 2 21)
  (assignParam (underP (U 0) (underP (U 0) (assignment (include 12 target {numbers} refl))))
    (raise 2 (param (param target (U 0)) (U 0)) {target} refl formed)))

symType : target ⊢ var 30 ∶ U 0
symType = renameTyped preserves (raise 5 C.Standard.Δ {O.client} refl C.symType)

textBytes = param (param target (U 0)) (U 0)
withText = param textBytes (arrow 1 32)
validInputs : Valid inputs
validInputs = param✓ (param✓ (param✓ (param✓ valid (universe′ 0)) (universe′ 0))
  (product (variable′ (skipP hereP)) (raise 3 (param textBytes (var 1)) {target} refl symType)))
  (product (variable′ (skipP hereP)) (raise 4 (param withText (var 1)) {target} refl symType))

transport : ∀ {k} (p : Projection (P.inputs numbers) k P.official) →
  inputs ⊢ sub σ (Projection.value p) ∶ sub σ (Projection.type p)
transport p = substitute supply (Projection.typing p)

-- Read the actual field by key, then substitute in both its type and value.
export : Attempt (List Term)
export = andThen (project 4 (P.inputs numbers) schema P.official 9) λ p →
  done (sub σ (Projection.type p) ∷ sub σ (Projection.value p) ∷ [])

selected : export ≡ done (U 0 ∷ up 4 carrier ∷ [])
selected = refl

atExport : ∀ s → inputs ⊢ up 4 (ren move (C.encode s)) ∶ up 4 carrier
atExport s = raise 4 inputs {target} refl (literal s)

-- Same family and field type, second site. The local key constructor is at 51.
second = ren move (up 3 (C.brand 0))
copyType = App (var 2) second
otherBrand : In (env inputs) (up 4 carrier) (up 4 copyType) → Empty
otherBrand e = different (sameVariable (expanded (lastArgument (three 51) (three 51)
  (lastArgument (variableHead 6) (variableHead 6) e))))
  where
    different : 8 ≡ 7 → Empty
    different ()

copiedEnd = up 4 (App (var 1) second)
copy : inputs ⊢ copiedEnd ∶ up 4 copyType
copy = raise 4 inputs {target} {App (var 1) second} {copyType} refl
  (apply′ (variable′ (skipP hereP)) (renameTyped preserves (raise 3 C.Standard.Δ {C.Γ} refl C.other)))

rejectCopy : inputs ⊢ copiedEnd ∶ up 4 carrier → Empty
rejectCopy p = otherBrand (unique {Γ = inputs} {t = copiedEnd}
  {A = up 4 carrier} {B = up 4 copyType} p copy)
