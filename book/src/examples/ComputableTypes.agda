{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ComputableTypes where

open import Agda.Primitive using (lsuc; _⊔_)
open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import RawTerms true
open import RawConversion true using (U; Steps; Seq; stop; _then_; ordinarySteps; both; equal; step; parallel; singleStep; stay)
open import RawExchange true using (Converts; follows; backwards; reduces; products; levels; meet-up-to-order; via)
open import RawDefinitions true using (substAll)
open import DeclarationCode using (mark)
open import RecordHeads using (Kind; shape; fixed; untouched; sort; arrow; recordType)
open import RecordAccessibility using (SN)
open import HeadExpansion using (Rigid; fresh; apply; projectFrom; keepsHead; ordinary)
open import RecordCandidates
open Dependent using (arrows; maps; module Function)
open import CandidateRows using (Rows; empty; add; transfer)

-- The interpretation of a lower universe is an input. No universe
-- can enter the interpretation without evidence from that input.
Sorts : ∀ i → Set (lsuc (lsuc i))
Sorts i = Nat → Candidate i → Set (lsuc i)

mutual
  data Meaning {i} (S : Sorts i) : Term → Candidate i → Set (lsuc i) where
    form : ∀ {t u k D} → SN t → Converts t u → View S k u D → Meaning S t D

  data View {i} (S : Sorts i) : Maybe Kind → Term → Candidate i → Set (lsuc i) where
    stuck : ∀ {t} → Rigid t → View S nothing t (up i base)
    sortAt : ∀ {j D} → S j D → View S (just sort) (U j) D
    piAt : ∀ {A B D} {F : ∀ x → Holds D x → Candidate i} →
           Meaning S A D → (∀ x (p : Holds D x) → Meaning S (B [ x ]) (F x p)) →
           View S (just arrow) (Pi A B) (arrows D F)
    rowAt : ∀ {ks xs D} → Rows (Meaning S) ks xs D → View S (just recordType) (mark ks xs) D

-- The universe predicate contains a candidate together with its derivation.
record Interpreted {i} (S : Sorts i) (A : Term) : Set (lsuc i) where
  constructor has
  pattern
  field
    predicate : Candidate i
    evidence : Meaning S A predicate

types : ∀ {i} → Sorts i → Candidate (lsuc i)
Holds (types S) = Interpreted S
terminates (types S) (has _ (form n _ _)) = n
neutral (types S) h n = has _ (form n (reduces equal) (stuck h))
back (types S) h n (has D (form _ eq v)) =
  has D (form n (follows (reduces (step (parallel (ordinary h)))) eq) v)

rigidShape : ∀ {t u} → Rigid t → Seq t u → shape u ≡ nothing
rigidShape fresh stop = refl
rigidShape (apply _) stop = refl
rigidShape (projectFrom _) stop = refl
rigidShape h (p then ps) = rigidShape (keepsHead h p) ps

stable : ∀ {i k t u D} {S : Sorts i} → View S k t D → Steps t u → shape u ≡ k
stable (stuck h) ps = rigidShape h (ordinarySteps ps)
stable (sortAt _) ps = fixed refl ps
stable (piAt _ _) ps = fixed refl ps
stable (rowAt _) ps = fixed refl ps

same : ∀ {i j k l t u D E} {S : Sorts i} {T : Sorts j} →
       View S k t D → View T l u E → Converts t u → k ≡ l
same d e eq with meet-up-to-order eq
... | via a p b = sym (stable d a) ∙ (untouched p ∙ stable e b)

record Equivalent {i j} (D : Candidate i) (E : Candidate j) : Set (i ⊔ j) where
  constructor iff
  field
    to : ∀ {r} → Holds D r → Holds E r
    from : ∀ {r} → Holds E r → Holds D r

open Equivalent public

Agree : ∀ {i j} → Sorts i → Sorts j → Set (lsuc i ⊔ lsuc j)
Agree S T = ∀ {k D E} → S k D → T k E → Equivalent D E

module Comparison {i j} {S : Sorts i} {T : Sorts j} (sorts : Agree S T) where
  -- Induct on the first derivation. The second may have different
  -- evidence, a different declaration order and a different Agda level.
  Good : Term → Candidate i → Set (i ⊔ lsuc j)
  Good A D = ∀ {B E} → Meaning T B E → Converts A B → Equivalent D E

  rowAgreement : ∀ {ks ls xs ys D E} → Rows Good ks xs D → Rows (Meaning T) ls ys E →
                 Converts (mark ks xs) (mark ls ys) → Equivalent D E
  rowAgreement a b eq = iff
    (transfer (λ ih e p → to (ih e p)) a b eq)
    (transfer (λ e ih p → from (ih e (backwards p))) b a (backwards eq))

  mutual
    agree : ∀ {A D} → Meaning S A D → Good A D
    agree (form _ a d) (form _ b e) eq = compare (same d e p) d e p
      where p = follows (backwards a) (follows eq b)

    compare : ∀ {k l A B D E} → k ≡ l → View S k A D → View T l B E → Converts A B → Equivalent D E
    compare refl (stuck _) (stuck _) _ = iff (λ p → lift (lower p)) (λ p → lift (lower p))
    compare refl (sortAt a) (sortAt b) eq with levels eq
    ... | refl = sorts a b
    compare refl (rowAt a) (rowAt b) eq = rowAgreement (prepare a) b eq
    compare refl (piAt a f) (piAt b g) eq with products eq
    ... | both dom cod = iff
      (λ m → maps (Function.normal m) λ {x} q →
        let p = from (agree a b dom) q in
        to (agree (f x p) (g x q) (substAll (single x) cod)) (Function.at m p))
      (λ m → maps (Function.normal m) λ {x} p →
        let q = to (agree a b dom) p in
        from (agree (f x p) (g x q) (substAll (single x) cod)) (Function.at m q))

    prepare : ∀ {ks xs D} → Rows (Meaning S) ks xs D → Rows Good ks xs D
    prepare empty = empty
    prepare (add n move a rest) = add n move (agree a) (λ x p → prepare (rest x p))

-- When forming one field, both interpretations of its tail are
-- already available. They differ by substitution for the first value.
tailTransport : ∀ {i ks xs} {D : Candidate i} {S : Sorts i} (B : ∀ x → Holds D x → Candidate i) →
                Agree S S →
                (∀ x (p : Holds D x) → Rows (Meaning S) ks
                  (subFields (liftS inner (single x)) xs) (B x p)) →
                Dependent.Transport D B
tailTransport {ks = ks} {xs} B sameSort tail {x} {y} p q h =
  from (Comparison.rowAgreement sameSort (Comparison.prepare sameSort (tail x p)) (tail y q)
    (reduces (step (singleStep (stay (mark ks xs))
      (parallel (ordinary h))))))
