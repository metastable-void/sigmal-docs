{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module CodeTermination where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawTerms true
open import RawConversion true
open import RawDefinitions true using (asRenaming)
open import DeclarationCode
open import DeclarationSteps using (singleCode; pickCode)
open import RecordAccessibility using (SN; substOne; substField; budget; smaller)
open import WellFounded using (intro)

open import RawTyping true using (nil)
open import NestedApplications using (In)
open import NestedTyping using (Valid; _⊢_∶_; atLevel)
open import CheckedCodes using (module Encoding)
open Encoding In using (encode)
open import InitializerBudget using (Closed; module Closure)
open import NestedBudget using (Halts)

renOne : ∀ {t u} ρ → One t u → One (ren ρ t) (ren ρ u)
renOne {t} {u} ρ p rewrite sym (asRenaming ρ t) | sym (asRenaming ρ u) =
  substOne (λ i → var (ρ i)) p

-- A parallel step can be reflexive. Here the image of an ordinary
-- contraction always contains exactly one ordinary contraction.
mutual
  simulate : ∀ {t u a} → Code t a → One t u → Σ Term (λ b → Both (Code u b) (One a b))
  simulate (plain f h) (inside p) with positions h p
  ... | _ , both g q = _ , both (plain f g) (inside q)
  simulate (record′ d) p with fieldTypes d p
  ... | _ , both e q = _ , both (record′ e) (inside (later (here (inside (later q)))))
  simulate (plain apply (plain function (_ ∷′ _ ∷′ t ∷′ empty) ∷′ x ∷′ empty)) contractApp =
    _ , both (Substitute.term (singleCode x) t) contractApp
  simulate (plain bind (_ ∷′ v ∷′ t ∷′ empty)) contractLet =
    _ , both (Substitute.term (singleCode v) t) contractLet
  simulate (plain read (plain value (_ ∷′ xs) ∷′ empty)) (contractGet p) =
    _ , both (pickCode p xs) (contractGet p)

  positions : ∀ {ds} {ts us xs : Fields ds} → Codes ts xs → OneField ts us →
              Σ (Fields ds) (λ ys → Both (Codes us ys) (OneField xs ys))
  positions (c ∷′ cs) (here p) with simulate c p
  ... | _ , both d q = _ , both (d ∷′ cs) (here q)
  positions (c ∷′ cs) (later p) with positions cs p
  ... | _ , both ds qs = _ , both (c ∷′ ds) (later qs)

  fieldTypes : ∀ {R S ks xs} → Table R ks xs → One R S →
               Σ (Fields (slots ks)) (λ ys → Both (Table S ks ys) (OneField xs ys))
  fieldTypes blank (inside ())
  fieldTypes (add n c d) (inside (here p)) with simulate c p
  ... | _ , both b q = _ , both (add n b d) (here (renOne suc q))
  fieldTypes (add {k} n c d) (inside (later (here p))) with fieldTypes d p
  ... | _ , both e q = _ , both (add n c e) (later (substField (pin k) q))

transfer : ∀ {t a} → Code t a → SN a → SN t
transfer {a = a} c (intro _ h) = intro _ λ u p → descend (simulate c p)
  where
    descend : ∀ {u} → Σ Term (λ b → Both (Code u b) (One a b)) → SN u
    descend (_ , both d q) = transfer d (h _ q)

-- This premise concerns codes of well-typed closed source types.
-- The inert wrapper is not itself required to type-check as source.
ClosedCodes : Set
ClosedCodes = ∀ {T a} → nil ⊢ T ∶ U 1 → Code T a → SN a

source : ClosedCodes → Closed SN
source h p with encode p
... | _ , c = transfer c (h p c)

strong : ClosedCodes → ∀ {Γ t T} → Valid Γ → Γ ⊢ t ∶ T → SN t
strong h = Closure.checked smaller (source h)

sufficient : ClosedCodes → Halts
sufficient h g (atLevel _ a) = budget (strong h g a)

module Test where
  open import Agda.Builtin.Sigma using (fst)
  open import RawTyping true using (hereP; hereD)
  open import NestedTyping using (table′; column; let′; universe′; variable′; emptyRow)

  -- Under the second field, X becomes a projection from the receiver.
  R = RCons on 4 (U 0) (RCons on 7 (Let (U 0) (var 0) (var 0)) (RNil on))
  S = RCons on 4 (U 0) (RCons on 7 (var 0) (RNil on))
  typed : nil ⊢ R ∶ U 1
  typed = table′ (column (miss (λ ()) none) (universe′ 0)
    (column none (let′ (universe′ 0) (variable′ hereP) (variable′ hereD)) emptyRow))

  stepInside : One R S
  stepInside = inside (later (here (inside (here contractLet))))

  keys = 4 ∷ 7 ∷ []
  X = Get on 4 (var 0)
  before : Code R (mark keys (U 0 ▹ Let (U 0) X (var 0) ▹ end))
  before = Agda.Builtin.Sigma.snd (encode typed)
  computed : fst (simulate before stepInside) ≡ mark keys (U 0 ▹ X ▹ end)
  computed = refl
