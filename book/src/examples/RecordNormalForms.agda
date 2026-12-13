{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordNormalForms where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (_,_)
open import RawTerms true
open import RawTyping true using (Context; env)
open import RawDefinitions true using (expand)
open import RawConversion true using (One; Steps; both; append)
open import RawExchange true using (Permutes; invert)
open import RawEquality true using (Decide; termEq; yes; no)
open import CanonicalEntries using (canon; same; reaches)
open import RecordConversion using (Normal; run; exhausted; answer)
open import RecordAccessibility using (budget)
open import DeclarationCode using (Code; unique)
open import CheckedCodes using (module Encoding)
open import NestedApplications using (In; reverse)
open Encoding In using (encode; expandedTerm)
open import NestedTyping using (Valid; _⊢_∶_; convert; atLevel)
open import NestedTransport using (substitute)
open import NestedExpansion using (assignment; unfold)
open import NestedReduction using (validType)
open import NestedPreservation using (many)
open import NestedConversion using (join; push; required)
open import RecordNormalization using (normalization)

-- Keep the typed reduct in its original binder order. Only its
-- comparison representation can be sorted freely.
record Result (Γ : Context) (t A : Term) : Set where
  constructor result
  field
    value : Term
    typed : Γ ⊢ value ∶ A
    path : Steps (sub (expand (env Γ)) t) value
    normal : Normal One value
    table : Term
    code : Code value table

  canonical = canon table

open Result

normalize : ∀ {Γ t A} → Valid Γ → Γ ⊢ t ∶ A → Result Γ t A
normalize {Γ} {t} g p with validType g p | substitute (assignment g) p
... | atLevel _ a | expanded with budget (normalization g expanded)
...   | k , done with run k (sub (expand (env Γ)) t)
...     | exhausted with done refl
...       | ()
normalize g p | atLevel _ a | expanded | k , done | answer v steps n
  with encode (many g expanded steps)
... | table , c = result v (convert (many g expanded steps) a (reverse (unfold g a))) steps n table c

carry : ∀ {t v x y} → Code t x → Steps t v → Code v y → Steps x y
carry c p d with push c p
... | _ , both e q rewrite unique d e = q

-- Independent paths to normal forms must give the same comparison
-- result, even when the input derivations use different types.
necessary : ∀ {Γ t u A B} → Valid Γ → Γ ⊢ t ∶ A → Γ ⊢ u ∶ B →
            (r : Result Γ t A) (s : Result Γ u B) →
            In (env Γ) t u → canonical r ≡ canonical s
necessary g p q r s eq with expandedTerm g p | expandedTerm g q
... | _ , c | _ , d = same (required c d (carry c (path r) (code r)) (carry d (path s) (code s))
    (code r) (code s) (normal r) (normal s) eq)

exchange : ∀ {x y} → canon x ≡ canon y → Permutes x y
exchange {x} {y} eq with reaches x
... | p rewrite eq = append p (invert (reaches y))

sufficient : ∀ {Γ t u A B} (r : Result Γ t A) (s : Result Γ u B) →
             canonical r ≡ canonical s → In (env Γ) t u
sufficient r s eq = join (path r) (code r) (exchange eq) (code s) (path s)

compare : ∀ {Γ t u A B} → Valid Γ → Γ ⊢ t ∶ A → Γ ⊢ u ∶ B → Decide (In (env Γ) t u)
compare g p q with normalize g p | normalize g q
... | r | s with termEq (canonical r) (canonical s)
...   | yes h = yes (sufficient r s h)
...   | no n = no (λ eq → n (necessary g p q r s eq))

module Test where
  open import NestedTyping using (table′; module Example)
  open Example using (valid; R; S; reversed; direct; viaS; evidence)
  open import CompareDeclarations using (module Cases)
  open Cases using (original; swapped)
  open import RawConversion true using (Empty)
  open import RawTyping true using (nil; param; hereD; hereP)
  open import NestedTyping using (nil✓; local✓; param✓; emptyRow; universe′; variable′)
  open import Agda.Builtin.Sigma using (snd)
  open import RecordDecisions using (infer)
  import NestedExamples as Nested

  before : value (normalize valid (table′ R)) ≡ original
  before = refl
  after : value (normalize valid (table′ S)) ≡ swapped
  after = refl
  reordered : canonical (normalize valid (table′ R)) ≡ canonical (normalize valid (table′ S))
  reordered = refl
  different : canonical (normalize valid (table′ R)) ≡ canonical (normalize valid (table′ reversed)) → Empty
  different ()
  called : canonical (normalize valid direct) ≡ canonical (normalize valid viaS)
  called = refl

  -- The same field name occurs at two depths. Only the outer
  -- projection can use the outer declaration's carrier.
  a = snd (evidence (infer nil✓ Nested.before))
  b = snd (evidence (infer nil✓ Nested.after))
  c = snd (evidence (infer nil✓ Nested.captured))

  sameBinder : In (env nil) Nested.before Nested.after
  sameBinder = evidence (compare nil✓ a b)
  wrongBinder : In (env nil) Nested.before Nested.captured → Empty
  wrongBinder = evidence (compare nil✓ a c)

  -- Expanding a local definition can itself reveal a declaration.
  g = local✓ nil✓ (universe′ 1) (table′ R)
  alias : value (normalize g (variable′ hereD)) ≡ original
  alias = refl

  -- Every projected field agrees vacuously, but there is no record eta rule.
  empty = RNil on
  emptyValue = Rec on [] empty end
  context = param nil empty
  ok : Valid context
  ok = param✓ nil✓ (table′ emptyRow)
  noEta : In (env context) (var 0) emptyValue → Empty
  noEta = evidence (compare ok (variable′ hereP) (snd (evidence (infer ok emptyValue))))
