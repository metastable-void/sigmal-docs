{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ArithmeticUniqueness where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawTerms true
open import RawConversion true as C using (Both; both; meet; stop; _then_; Empty; Absent; miss; U; equal)
open import RawTyping true using (Context; param; local; env; Field; head; next; lookupUnique; maxN)
import RawDefinitions true as D
import RawRecordTransport true as Transport
import RawExchange true as X
import FunctionTerms as F
import ArithmeticConversion as A
import ArithmeticFunctions as L
import ArithmeticContexts as H
import ArithmeticParallel as Parallel
import ArithmeticOverlap as Overlap
import ArithmeticProducts as P
open import ArithmeticScope using (Prefix; module With; placed)
open import ArithmeticSubstitution using (module Under)

module Using (Law : F.Term → F.Term → Set) (match : P.Fits Law) where
  module Products = P.Using Law match
  open With Law using (Compare; module J; move; recover; scoped; ordinary)
  open Under Law using (argument; subRow)
  open Products using (levels; products)
  open J
  open H.Closure (P.Rule Law) using (Via; chain; back; exact)

  private
    open Products.Join using (Many; join; compute; reorder; arithmetic)
    open Parallel.Steps (P.Rule Law) using (sound; keep; _▸_; done)
    open Overlap.With (P.Rule Law) using (reduce; permute)

    -- Exchanging literal entries leaves the keys in a declaration in place.
    data Column (n : Nat) (e : Enabled true) (k : Nat) (A B : Term) : Term → Set where
      parts : ∀ {P Q} → Via n A P → Via (suc n) B Q → Column n e k A B (RCons e k P Q)

    extend : ∀ {n e k A B P Q t} → Via n A P → Via (suc n) B Q →
      Column n e k P Q t → Column n e k A B t
    extend a b (parts x y) = parts (chain a x) (chain b y)

    split : ∀ {n e k A B t} → Many n (RCons e k A B) t → Column n e k A B t
    split stop = parts (exact refl) (exact refl)
    split (compute (C.keep (x C.▸ y C.▸ C.done)) then p) = extend (reduce x) (reduce y) (split p)
    split (reorder (X.node′ (x X.∥ y X.∥ X.nil)) then p) = extend (permute x) (permute y) (split p)
    split (arithmetic (keep (x ▸ y ▸ done)) then p) = extend (sound x) (sound y) (split p)

    nil : ∀ {n e t} → Many n (RNil e) t → t ≡ RNil e
    nil stop = refl
    nil (compute (C.keep C.done) then p) = nil p
    nil (reorder (X.node′ X.nil) then p) = nil p
    nil (arithmetic (keep done) then p) = nil p

    separate : ∀ {n e h k A B} → Via n (RNil e) (RCons h k A B) → Empty
    separate q with join q
    ... | meet _ a b with split b | nil a
    ...   | parts _ _ | ()

    columns : ∀ {n e h k j A B P Q} → Via n (RCons e k A B) (RCons h j P Q) →
      Both (k ≡ j) (Both (Via n A P) (Via (suc n) B Q))
    columns q with join q
    ... | meet _ a b with split a | split b
    ...   | parts l r | parts u v = both refl (both (chain l (back u)) (chain r (back v)))

  module Inspect (n : Nat) (Γ : Context) (p : Prefix n Γ) where
    module Base = Products.At n Γ p
    module Eq = A.Closure Law (env Γ) (placed n)

    disjoint : ∀ {e h k A B} → Compare (env Γ) (RNil e) (RCons h k A B) → Empty
    disjoint q = separate (Base.forward q)

    splitRow : ∀ {e h k j A B P Q} → Compare (env Γ) (RCons e k A B) (RCons h j P Q) →
      Both (k ≡ j) (Both (Compare (env Γ) A P) (Compare (D.assume (env Γ)) B Q))
    splitRow {A = A} {B} {P} {Q} q with columns (Base.forward q)
    ... | both k (both a b) = both k (both (Base.restore {A} {P} a)
      (Products.At.restore (suc n) (param Γ A) p {B} {Q} b))

    reverse : ∀ {x y} → Compare (env Γ) x y → Compare (env Γ) y x
    reverse a = scoped n Γ p refl (Eq.reverse (recover n Γ p a))

    trans : ∀ {x y z} → Compare (env Γ) x y → Compare (env Γ) y z → Compare (env Γ) x z
    trans a b = scoped n Γ p refl (Eq.trans (recover n Γ p a) (recover n Γ p b))

    fill : ∀ t {x y} → Compare (env Γ) x y → Compare (env Γ) (t [ x ]) (t [ y ])
    fill t q = scoped n Γ p refl (Base.fill t (recover n Γ p q))

    -- The environment forgets the field type. Any annotation, here U 0,
    -- gives the same parameter slot when specializing the raw comparison.
    supply : ∀ {B Q} x → Compare (D.assume (env Γ)) B Q → Compare (env Γ) (B [ x ]) (Q [ x ])
    supply x = move (suc n) n (param Γ (C.U 0)) Γ (single x) p p (D.supply x) (λ _ → refl)

    module Walk = Transport.Using Compare Γ ordinary reverse trans disjoint splitRow supply fill
      (λ x → subRow (argument n p x)) (Under.fieldType Law n p)

  private
    absurd : ∀ {X : Set} → Empty → X
    absurd ()

    right : ∀ {X Y : Set} → Both X Y → Y
    right (both _ y) = y

    module FieldsAt (n : Nat) (Γ : Context) (p : Prefix n Γ) where
      open Inspect n Γ p

      -- A declared key cannot occur again after specializing the tail.
      absent : ∀ {e h r k ks R i A} → Row h Γ ks R i →
        (∀ {j B} → Field e r j R B → Γ ⊢ Get e j r ∶ B) →
        Field e r k R A → Absent k ks → Empty
      absent (column _ _ _) typed head (miss no _) = no refl
      absent (column _ _ b) typed (next q) (miss _ a) =
        absent (subRow (argument n p (typed head)) b) (λ f → typed (next f)) q a

      same : ∀ {e h r k j ks R i A B} → Row h Γ ks R i →
        (∀ {j T} → Field e r j R T → Γ ⊢ Get e j r ∶ T) →
        Field e r k R A → Field e r j R B → k ≡ j → A ≡ B
      same {on} _ typed head head _ = refl
      same {on} (column no _ b) typed head (next q) refl =
        absurd (absent (subRow (argument n p (typed head)) b) (λ g → typed (next g)) q no)
      same {on} (column no _ b) typed (next q) head refl =
        absurd (absent (subRow (argument n p (typed head)) b) (λ g → typed (next g)) q no)
      same {on} (column _ _ b) typed (next q) (next r) eq =
        same (subRow (argument n p (typed head)) b) (λ f → typed (next f)) q r eq

      -- Move one selection across the conversion, then compare within one row.
      result : ∀ {e r k ks R S i A B} → Field e r k R A → Row e Γ ks S i → Γ ⊢ r ∶ S →
        Field e r k S B → Compare (env Γ) R S → Compare (env Γ) A B
      result {e} {r} {k} {S = S} {A = A} {B} f h x g eq =
        finish (Walk.follow f h (get′ h x) eq (ordinary (D.raw equal)))
        where
          finish : Σ Term (λ T → Both (Field e r k S T) (Compare (env Γ) A T)) → Compare (env Γ) A B
          finish (_ , both u q) rewrite same h (get′ h x) u g refl = q

  mutual
    unique : ∀ n {Γ t A B} → Prefix n Γ → Γ ⊢ t ∶ A → Γ ⊢ t ∶ B → Compare (env Γ) A B
    unique n {Γ} p (convert t _ c) u =
      Inspect.trans n Γ p (Inspect.reverse n Γ p c) (unique n p t u)
    unique n {Γ} p t (convert u _ c) = Inspect.trans n Γ p (unique n p t u) c
    unique n p (variable′ a) (variable′ b) = ordinary (D.raw (D.equality (lookupUnique a b)))
    unique n p (universe′ _) (universe′ _) = ordinary (D.raw equal)
    unique n {Γ} p (product {A} a b) (product c d) = ordinary (D.raw (D.equality (cong U
      (cong₂ maxN (levels n Γ p (unique n p a c))
        (levels (suc n) (param Γ A) p (unique (suc n) p b d))))))
    unique n p (lambda _ _ _) (lambda _ _ _) = ordinary (D.raw equal)
    unique n {Γ} p (apply′ {a = x} f _) (apply′ g _) =
      Inspect.supply n Γ p x (right (products n Γ p (unique n p f g)))
    unique n {Γ} p (let′ {A} {v} _ _ t) (let′ _ _ u) =
      move (suc n) n (local Γ A v) Γ (single v) p p (D.discharge v) (λ _ → refl) (unique (suc n) p t u)
    unique n p (literal′ _ _ _ _ _) (literal′ _ _ _ _ _) = ordinary (D.raw equal)
    unique n {Γ} p (get′ _ x f) (get′ h y g) = FieldsAt.result n Γ p f h y g (unique n p x y)
    unique n p (table′ h) (table′ g) = ordinary (D.raw (D.equality (cong U (rowLevel n p h g))))

    rowLevel : ∀ n {Γ e h ks js R i j} → Prefix n Γ → Row e Γ ks R i → Row h Γ js R j → i ≡ j
    rowLevel n p emptyRow emptyRow = refl
    rowLevel n {Γ} p (column _ a b) (column _ c d) =
      cong₂ maxN (levels n Γ p (unique n p a c)) (rowLevel (suc n) p b d)

open Using A.Equation P.roots public
module Extended = Using L.Law P.Functions.pairs
