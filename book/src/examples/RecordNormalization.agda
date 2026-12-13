{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordNormalization where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (_,_)
open import RawTerms true
open import RawConversion true using (U; Select; pick; pickWalk)
open import RawDefinitions true using (dropRaised)
open import RawExchange true using (backwards)
open import RawTyping true using (param)
open import NestedTyping hiding (unique)
open import NestedApplications using (In)
open import NestedReduction using (validType)
open import NestedFields using (distinct; entry)
open import NestedTransport using (raisedImage)
open import CheckedCodes using (Encoded; module Encoding)
open Encoding In using (encode; declaration)
open import DeclarationCode renaming (product to arrow; value to literal)
open import DeclarationSteps using (singleCode; pickCode)
open import WellFounded using (_≤_; reflexive; transitive)
open import ReplayBudget using (leftBound; rightBound)
open import RecordAccessibility using (SN)
open import CandidateRows as Rows using ()
open import ComputableFunctions using (Has; typeOfSort; normal; letAt; retag; module Product)
import ComputableFunctions as Functions
open import ComputableRows using (TableAt; sortOf; get)
import ComputableRows as Tables
open import ComputableEntries using (Supplied; supply; tableValue)
open import ComputableEnvironment
open import CodeTermination using (ClosedCodes; strong; sufficient)
open import NestedBudget using (Halts)

typeCode : ∀ {Γ t A} → Valid Γ → Γ ⊢ t ∶ A → Encoded A
typeCode g p with validType g p
... | atLevel _ a = encode a

retype : ∀ σ {T a b t} → Code T a → Code T b → Has t (sub σ a) → Has t (sub σ b)
retype σ c d h rewrite unique d c = h

-- Compose the two substitutions under the table's extra receiver binder.
module Compose = Fusion terms terms terms (λ τ σ υ → ∀ i → sub τ (σ i) ≡ υ i)
  (λ τ σ υ e i → e i) subSubAt

openFields : ∀ {ds} σ x (xs : Fields ds) →
  subFields (liftS inner (single x)) (subFields (liftS inner (liftS inner σ)) xs) ≡
  subFields (liftS inner (consSub x σ)) xs
openFields σ x xs = Compose.fields _ _ _ (subSubAt inner (single x) (liftS inner σ) (consSub x σ)
  (λ { zero → refl ; (suc i) → dropRaised x (σ i) })) xs

fill : ∀ {ds} σ x (xs : Fields ds) →
  subFields (liftS inner σ) (subFields (liftS inner (single x)) xs) ≡
  subFields (liftS inner (single (sub σ x))) (subFields (liftS inner (liftS inner σ)) xs)
fill σ x xs = Compose.fields _ _ _
  (subSubAt inner σ (single x) (consSub (sub σ x) σ) (λ { zero → refl ; (suc _) → refl })) xs ∙
  sym (openFields σ (sub σ x) xs)

body : ∀ σ v {t x T b} → Code t x → Code T b → Has (sub (consSub v σ) x) (sub (consSub v σ) b) →
       Has (sub (liftS inner σ) x [ v ]) (sub (liftS inner σ) b [ v ])
body σ v {x = x} {b = b} _ _ h rewrite openSub σ v x | openSub σ v b = h

instantiate : ∀ σ {t a v B b d} → Code a v → Code B b → Code (B [ a ]) d →
              Has t (sub (liftS inner σ) b [ sub σ v ]) → Has t (sub σ d)
instantiate σ {v = v} {b = b} c e d h
  rewrite unique d (Substitute.term (singleCode c) e) | subSingle σ b v = h

projection : ∀ σ x {ks k} (p : Select k ks) ys →
             Has (Get on k (sub σ x)) (pick p (subFields (liftS inner σ) ys) [ sub σ x ]) →
             Has (Get on k (sub σ x)) (sub σ (pick p ys [ x ]))
projection σ x p ys h rewrite subSingle σ (pick p ys) x | pickWalk terms (liftS inner σ) p ys refl = h

mutual
  -- The two codes come from the source term and its assigned type.
  fundamental : ∀ {Γ σ t T x a} → Model Γ σ → Γ ⊢ t ∶ T → Code t x → Code T a →
                Has (sub σ x) (sub σ a)
  fundamental m (variable′ p) index d = typed m p d
  fundamental {σ = σ} m (universe′ i) (plain sort empty) d =
    retype σ (plain sort empty) d (typeOfSort i)
  fundamental {σ = σ} m (product {i = i} {j} a b) (plain arrow (c ∷′ e ∷′ empty)) d =
    retype σ (plain sort empty) d (Product.product i j _ _ (fundamental m a c (plain sort empty))
      (under m a c b e (plain sort empty)))
  fundamental {σ = σ} m (lambda {i = i} {j} a b t) (plain function (c ∷′ e ∷′ f ∷′ empty)) d =
    retype σ (plain arrow (c ∷′ e ∷′ empty)) d
      (Product.abstractTerm i j _ _ (fundamental m a c (plain sort empty))
        (under m a c b e (plain sort empty)) _ (under m a c t f e))
  fundamental {σ = σ} m (apply′ f a) (plain apply (c ∷′ e ∷′ empty)) d with typeCode (valid m) f
  ... | _ , u@(plain arrow (l ∷′ r ∷′ empty)) =
    instantiate σ e r d (Functions.apply (fundamental m f c u) (fundamental m a e l))
  fundamental {σ = σ} m (let′ a v t) (plain bind (c ∷′ e ∷′ f ∷′ empty)) d
    with typeCode (local✓ (valid m) a v) t
  ... | _ , b = instantiate σ e b d
    (letAt (normal (fundamental m a c (plain sort empty))) (normal h) (body σ _ f b
      (fundamental (define m a v c e h) t f b)))
    where h = fundamental m v e c
  fundamental m (convert p _ eq) c d with typeCode (valid m) p
  ... | _ , a = retag (compare m a d eq) (fundamental m p c a)
  fundamental {σ = σ} m (table′ {on} {i = i} r) c d with declaration r
  ... | _ , h rewrite unique c (record′ h) =
    retype σ (plain sort empty) d (sortOf (rows m r h (reflexive i)))
  fundamental {σ = σ} m (literal′ {on} {i = i} r t eq covers es) (plain literal (c ∷′ cs)) d
    with declaration r
  ... | _ , h = retag (backwards (compare m d (record′ h) eq))
    (tableValue (distinct h) covers (rows m r h (reflexive i))
      (normal (fundamental m t c (plain sort empty))) (items m h es cs _))
  fundamental {σ = σ} m (get′ {on} {i = i} r t f) (plain read (c ∷′ empty)) d with declaration r
  ... | ys , h with entry h c f
  ...   | p , a = retype σ a d (projection σ _ p ys
    (get (rows m r h (reflexive i)) (fundamental m t c (record′ h)) p))

  under : ∀ {Γ σ A i a t x T b} → Model Γ σ → Γ ⊢ A ∶ U i → Code A a →
          param Γ A ⊢ t ∶ T → Code t x → Code T b → ∀ v → Has v (sub σ a) →
          Has (sub (liftS inner σ) x [ v ]) (sub (liftS inner σ) b [ v ])
  under {σ = σ} m a c t e d v h = body σ v e d (fundamental (assume m a c h) t e d)

  -- Read the key list from the table. The typing and coding derivations
  -- follow the same declaration, so the field labels already agree.
  rows : ∀ {Γ σ ls ks R i n ys} → Model Γ σ → Row on Γ ls R i → Table R ks ys → i ≤ n →
         TableAt n ks (subFields (liftS inner σ) ys)
  rows m emptyRow blank le = _ , Rows.empty
  rows {σ = σ} m (column {k} {i = i} {j} _ a r) (add {a = A} {ks} {ys} absent c h) le
    rewrite raisedImage σ A | Substitute.pass {ks} σ k ys =
      Tables.extend {ks = ks} {xs = subFields (liftS inner (liftS inner σ)) ys}
        (transitive (leftBound i j) le) absent (fundamental m a c (plain sort empty)) tail
    where
      tail : ∀ x → Has x (sub σ A) → TableAt _ ks
        (subFields (liftS inner (single x)) (subFields (liftS inner (liftS inner σ)) ys))
      tail x t rewrite openFields σ x ys =
        rows (assume m a c t) r h (transitive (rightBound i j) le)

  -- Collect initializer evidence before proving anything about the literal.
  items : ∀ {Γ σ ks R ys js xs zs} → Model Γ σ → Table R ks ys → Entries on Γ js xs R →
          Codes xs zs → ∀ T → Supplied js (subFields σ zs) T ks (subFields (liftS inner σ) ys)
  items m blank complete cs T ()
  items {σ = σ} {zs = zs} m (add {k} {a = A} {ks} {ys} _ c h) (value p t rest) cs T
    with fundamental m t (pickCode p cs) c
       | items m (Substitute.table (singleCode (pickCode p cs)) h) rest cs T
  ... | v | tail rewrite raisedImage σ A | Substitute.pass {ks} σ k ys
                       | fill σ (pick p zs) ys | pickWalk terms σ p zs refl =
    supply {ks = ks} {ys = subFields (liftS inner (liftS inner σ)) ys} p v tail

closed : ClosedCodes
closed {a = a} p c with normal (fundamental origin p c (plain sort empty))
... | h rewrite subId var (λ _ → refl) a = h

normalization : ∀ {Γ t T} → Valid Γ → Γ ⊢ t ∶ T → SN t
normalization = strong closed

halts : Halts
halts = sufficient closed
