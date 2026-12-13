{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module LabelTyping where

open import Agda.Builtin.Bool using (true)
open import RawTerms true
open import RawConversion true using (Absent; none; miss; pick)
open import RawTyping true using (Covers; Lookup; hereP; skipP; hereD; skipD;
  Field; head; next)
open import NestedTyping
open import FieldLabels
open import LabelConversion using (context; module Under)

module Change (f : Labels) (inj : Injective f) where
  open Source f
  open Keys f inj
  open Under f using (preserves)

  -- For an unused output label there need not be a preimage.
  missing : ∀ ks {i k} → Absent i (keys f ks) → i ≡ f k → Absent k ks
  missing [] none e = none
  missing (_ ∷ ks) (miss n p) e = miss (λ q → n (e ∙ cong f q)) (missing ks p e)

  covers : ∀ ks js → Covers ks js → Covers (keys f ks) (keys f js)
  covers ks [] c p = none
  covers ks (j ∷ js) c p = miss (λ e → conflict (c (missing ks p e)))
    (covers ks js (λ a → tail (c a)) p)
    where
      open import RawConversion true using (Empty)
      conflict : Absent j (j ∷ js) → Empty
      conflict (miss n _) = n refl
      tail : ∀ {i} → Absent i (j ∷ js) → Absent i js
      tail (miss _ a) = a

  lookup : ∀ {Γ i A} → Lookup Γ i A → Lookup (context f Γ) i (term A)
  lookup (hereP {A = A}) rewrite rename suc A = hereP
  lookup (hereD {A = A}) rewrite rename suc A = hereD
  lookup (skipP {B = B} p) rewrite rename suc B = skipP (lookup p)
  lookup (skipD {B = B} p) rewrite rename suc B = skipD (lookup p)

  fieldAt : ∀ {r k R A} → Field on r k R A → Field on (term r) (f k) (term R) (term A)
  fieldAt head = head
  fieldAt {r} (next {j} {B = B} p) with fieldAt p
  ... | q rewrite singleAt B (Get on j r) = next q

  mutual
    typed : ∀ {Γ t A} → Γ ⊢ t ∶ A → context f Γ ⊢ term t ∶ term A
    typed (variable′ p) = variable′ (lookup p)
    typed (universe′ i) = universe′ i
    typed (product a b) = product (typed a) (typed b)
    typed (lambda a b t) = lambda (typed a) (typed b) (typed t)
    typed (apply′ {B = B} {a = a} h x) rewrite singleAt B a = apply′ (typed h) (typed x)
    typed (let′ {v = v} {B = B} a x t) rewrite singleAt B v = let′ (typed a) (typed x) (typed t)
    typed {Γ} (convert {A = A} {B} t b eq) = convert (typed t) (typed b) (preserves inj Γ {A} {B} eq)
    typed (table′ {on} r) = table′ (row r)
    typed {Γ} (literal′ {on} {ks} {R} {T} {js = js} r a eq c xs) =
      literal′ (row r) (typed a) (preserves inj Γ {T} {R} eq) (covers ks js c) (items xs)
    typed (get′ {on} r t key) = get′ (row r) (typed t) (fieldAt key)

    row : ∀ {Γ ks R i} → Row on Γ ks R i → Row on (context f Γ) (keys f ks) (term R) i
    row emptyRow = emptyRow
    row (column n a r) = column (absent n) (typed a) (row r)

    items : ∀ {Γ js xs R} → Entries on Γ js xs R →
            Entries on (context f Γ) (keys f js) (entries js xs) (term R)
    items complete = complete
    items {xs = xs} (value {B = B} p t es) with typed t | items es
    ... | u | ys rewrite singleAt B (pick p xs) | selected p xs = value (select p) u ys

  valid : ∀ {Γ} → Valid Γ → Valid (context f Γ)
  valid nil✓ = nil✓
  valid (param✓ g t) = param✓ (valid g) (typed t)
  valid (local✓ g a t) = local✓ (valid g) (typed a) (typed t)
