{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module DeclarationCode where

open import Agda.Builtin.Bool using (true)
open import RawTerms true
open import RawConversion true using (Absent)
open import RawDefinitions true using (asRenaming; expandShift)

-- Only a declaration can produce this inert wrapper. Its inner binder
-- stands for the receiver, and the enclosed literal stores field types.
mark : (ks : List Nat) → Fields (slots ks) → Term
mark ks xs = RCons on 0 (RNil on) (Rec on ks (RNil on) xs)

-- A tail already refers to the receiver at zero. Replace its next
-- variable by the projection of the field we just crossed.
pin : Nat → Sub
pin k zero = var 0
pin k (suc zero) = Get on k (var 0)
pin k (suc (suc i)) = var (suc i)

data Direct : Form → Set where
  atom : ∀ {i} → Direct (constant i)
  sort : ∀ {i} → Direct (universe i)
  product : Direct pi
  function : Direct lam
  apply : Direct app
  bind : Direct def
  value : ∀ {ks} → Direct (literal on ks)
  read : ∀ {k} → Direct (project on k)

mutual
  data Code : Term → Term → Set where
    index : ∀ {i} → Code (var i) (var i)
    plain : ∀ {f xs ys} → Direct f → Codes xs ys → Code (node f xs) (node f ys)
    record′ : ∀ {R ks xs} → Table R ks xs → Code R (mark ks xs)

  data Codes : ∀ {ds} → Fields ds → Fields ds → Set where
    empty : Codes end end
    _∷′_ : ∀ {d ds t u} {xs ys : Fields ds} → Code t u → Codes xs ys →
           Codes (_▹_ {d} t xs) (u ▹ ys)

  data Table : Term → (ks : List Nat) → Fields (slots ks) → Set where
    blank : Table (RNil on) [] end
    add : ∀ {k A B a ks xs} → Absent k ks → Code A a → Table B ks xs →
          Table (RCons on k A B) (k ∷ ks) (ren suc a ▹ subFields (pin k) xs)

infixr 8 _∷′_

open Traversal

module Lift {E : Set} (w : Traversal E) (Rel : E → E → Set)
  (atIndex : ∀ {x y} → Rel x y → ∀ i → Code (at w x i) (at w y i))
  (below : ∀ d {x y} → Rel x y → Rel (under w d x) (under w d y))
  (flat : ∀ x → under w outer x ≡ x)
  (shift : ∀ y t → walk w (under w inner y) (ren suc t) ≡ ren suc (walk w y t))
  (through : ∀ y k t → walk w (under w inner y) (sub (pin k) t) ≡
                       sub (pin k) (walk w (under w inner (under w inner y)) t))
  where
  pass : ∀ {ks} y k (xs : Fields (slots ks)) →
         walkFields w (under w inner y) (subFields (pin k) xs) ≡
         subFields (pin k) (walkFields w (under w inner (under w inner y)) xs)
  pass {[]} y k end = refl
  pass {_ ∷ ks} y k (t ▹ xs)
    rewrite flat (under w inner y) | flat (under w inner (under w inner y)) = cong₂ _▹_ (through y k t) (pass {ks} y k xs)

  mutual
    term : ∀ {x y t u} → Rel x y → Code t u → Code (walk w x t) (walk w y u)
    term p index = atIndex p _
    term p (plain f xs) = plain f (fields p xs)
    term p (record′ h) = record′ (table p h)

    fields : ∀ {x y ds} {xs ys : Fields ds} → Rel x y → Codes xs ys →
             Codes (walkFields w x xs) (walkFields w y ys)
    fields p empty = empty
    fields p (_∷′_ {d} t ts) = term (below d p) t ∷′ fields p ts

    table : ∀ {x y R ks xs} → Rel x y → Table R ks xs →
            Table (walk w x R) ks (walkFields w (under w inner y) xs)
    table p blank = blank
    table {x} {y} p (add {k} {a = a} {ks} {xs} n t d)
      rewrite flat x | flat (under w inner y) | shift y a | pass {ks} y k xs =
      add n (term p t) (table (below inner p) d)

renamePin : ∀ ρ k t → ren (liftR inner ρ) (sub (pin k) t) ≡
            sub (pin k) (ren (liftR inner (liftR inner ρ)) t)
renamePin ρ k t = renSub (liftR inner ρ) (pin k) rhs (λ _ → refl) t ∙
  sym (subRen (pin k) (liftR inner (liftR inner ρ)) rhs same t)
  where
    rhs = λ i → ren (liftR inner ρ) (pin k i)
    same : ∀ i → pin k (liftR inner (liftR inner ρ) i) ≡ rhs i
    same zero = refl
    same (suc zero) = refl
    same (suc (suc i)) = refl

module Rename = Lift names _≡_ (λ { refl i → index }) (λ { _ refl → refl })
                     (λ _ → refl) renWeaken renamePin

pinShift : ∀ k t → sub (pin k) (ren suc (ren suc t)) ≡ ren suc t
pinShift k t = subRen (pin k) suc (λ i → pin k (suc i)) (λ _ → refl) (ren suc t) ∙
  (subRen (λ i → pin k (suc i)) suc (λ i → var (suc i)) (λ _ → refl) t ∙ asRenaming suc t)

subPin : ∀ σ k t → sub (liftS inner σ) (sub (pin k) t) ≡
         sub (pin k) (sub (liftS inner (liftS inner σ)) t)
subPin σ k t = subSub (liftS inner σ) (pin k) rhs (λ _ → refl) t ∙
  sym (subSub (pin k) (liftS inner (liftS inner σ)) rhs same t)
  where
    rhs = λ i → sub (liftS inner σ) (pin k i)
    same : ∀ i → sub (pin k) (liftS inner (liftS inner σ) i) ≡ rhs i
    same zero = refl
    same (suc zero) = refl
    same (suc (suc i)) = pinShift k (σ i)

Related : Sub → Sub → Set
Related σ τ = ∀ i → Code (σ i) (τ i)

extend : ∀ d {σ τ} → Related σ τ → Related (liftS d σ) (liftS d τ)
extend outer p = p
extend inner p zero = index
extend inner p (suc i) = Rename.term {suc} refl (p i)

module Substitute = Lift terms Related (λ p → p) extend (λ _ → refl)
  (λ σ → expandShift σ (liftS inner σ) (λ _ → refl)) subPin

-- Different derivations for the same term produce identical codes.
mutual
  unique : ∀ {t a b} → Code t a → Code t b → a ≡ b
  unique index index = refl
  unique (plain _ a) (plain _ b) = cong (node _) (uniqueFields a b)
  unique (plain () _) (record′ blank)
  unique (plain () _) (record′ (add _ _ _))
  unique (record′ blank) (plain () _)
  unique (record′ (add _ _ _)) (plain () _)
  unique (record′ a) (record′ b) = uniqueTable a b mark

  uniqueFields : ∀ {ds} {xs ys zs : Fields ds} → Codes xs ys → Codes xs zs → ys ≡ zs
  uniqueFields empty empty = refl
  uniqueFields (a ∷′ xs) (b ∷′ ys) = cong₂ _▹_ (unique a b) (uniqueFields xs ys)

  uniqueTable : ∀ {R ks ls xs ys} → Table R ks xs → Table R ls ys →
                (f : ∀ js → Fields (slots js) → Term) → f ks xs ≡ f ls ys
  uniqueTable blank blank f = refl
  uniqueTable (add {k} {a = t} _ a xs) (add _ b ys) f with unique a b
  ... | refl = uniqueTable xs ys (λ js zs → f (k ∷ js) (ren suc t ▹ subFields (pin k) zs))
