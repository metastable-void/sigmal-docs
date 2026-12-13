{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module FiniteLabels where

open import Agda.Builtin.Bool using (true; false)
open import RawTerms true
open import RawConversion true using (U)
open import RawTyping true using (Context; nil; param; local)
open import FunctionNormalization using (natEq; absurd)
open import FieldLabels using (Labels; module Source)
open import LabelReplay using (Inverse; injective; module Renumber; verdict)
open import LabelConversion using (context)
open import RecordDecisions using (replay)
open import FunctionChecking using (Decide; yes; no)
open import RecordKeyReplay using (Member; here; later)

swap : Nat → Nat → Labels
swap a b c with natEq a c | natEq b c
... | yes _ | _ = b
... | no _ | yes _ = a
... | no _ | no _ = c

left : ∀ a b → swap a b a ≡ b
left a b with natEq a a | natEq b a
... | yes _ | _ = refl
... | no n | _ with n refl
... | ()

right : ∀ a b → swap a b b ≡ a
right a b with natEq a b | natEq b b
... | yes e | _ = sym e
... | no _ | yes _ = refl
... | no _ | no n with n refl
... | ()

fixed : ∀ a b c → (a ≡ c → b ≡ c) → (b ≡ c → a ≡ c) → swap a b c ≡ c
fixed a b c f g with natEq a c | natEq b c
... | yes e | _ = f e
... | no _ | yes e = g e
... | no _ | no _ = refl

twice : ∀ a b → Inverse (swap a b) (swap a b)
twice a b c with natEq a c | natEq b c
... | yes e | _ = right a b ∙ e
... | no _ | yes e = left a b ∙ e
... | no m | no n = fixed a b c (λ e → absurd (m e)) (λ e → absurd (n e))

-- The two temporary tables need only contain the keys used in this judgment.
module Tables {K : Set} (same : (x y : K) → Decide (x ≡ y)) (xs ys : List K) where
  open RecordKeyReplay.Labels same using (slot; sameSlot; sameKey)

  Into : List K → List K → Set
  Into ks table = ∀ {k} → Member k ks → Member k table

  record Match (ks : List K) (l : Into ks xs) (r : Into ks ys) : Set where
    constructor match
    pattern
    field
      to from : Labels
      back : Inverse to from
      forth : Inverse from to
      fits : ∀ {k} (p : Member k ks) → to (slot (l p)) ≡ slot (r p)

    open Renumber to from back forth public

  build : ∀ ks (l : Into ks xs) (r : Into ks ys) → Match ks l r
  build [] l r = match (λ i → i) (λ i → i) (λ _ → refl) (λ _ → refl) (λ ())
  build (k ∷ ks) l r with build ks (λ p → l (later p)) (λ p → r (later p))
  ... | match f g inv rev tail = match (λ i → s (f i)) (λ i → g (s i))
      (λ i → cong g (twice a b (f i)) ∙ inv i) (λ i → cong s (rev (s i)) ∙ twice a b i) fits
    where
    a = f (slot (l here))
    b = slot (r here)
    s = swap a b

    -- Repeated keys already agree. A distinct key hits neither end of the swap.
    fits : ∀ {j} (p : Member j (k ∷ ks)) → s (f (slot (l p))) ≡ slot (r p)
    fits here = left a b
    fits (later p) = fixed a b _ old new ∙ tail p
      where
      old : a ≡ f (slot (l (later p))) → b ≡ f (slot (l (later p)))
      old eq with sameSlot (l here) (l (later p)) (injective f g inv eq)
      ... | refl = sameKey (r here) (r (later p)) ∙ sym (tail p)

      new : b ≡ f (slot (l (later p))) → a ≡ f (slot (l (later p)))
      new eq with sameSlot (r here) (r (later p)) (eq ∙ tail p)
      ... | refl = cong f (sameKey (l here) (l (later p)))

  -- Each pair of occurrences refers to one resolved key. The tables may
  -- contain additional keys and may put the first occurrence anywhere.
  module Together (ks : List K) (l : Into ks xs) (r : Into ks ys) where
    open Match (build ks l r)
    open Source to using (term; entries)
    open FieldLabels using (keys)

    mutual
      data Terms : Term → Term → Set where
        ref : ∀ i → Terms (var i) (var i)
        level : ∀ i → Terms (U i) (U i)
        atom : ∀ i → Terms (node (constant i) end) (node (constant i) end)
        pi′ : ∀ {A B C D} → Terms A C → Terms B D → Terms (Pi A B) (Pi C D)
        lam′ : ∀ {A B t C D u} → Terms A C → Terms B D → Terms t u → Terms (Lam A B t) (Lam C D u)
        app′ : ∀ {f x g y} → Terms f g → Terms x y → Terms (App f x) (App g y)
        let′ : ∀ {A v t B w u} → Terms A B → Terms v w → Terms t u → Terms (Let A v t) (Let B w u)
        empty : Terms (RNil on) (RNil on)
        field′ : ∀ {k A B C D} (p : Member k ks) → Terms A C → Terms B D →
                 Terms (RCons on (slot (l p)) A B) (RCons on (slot (r p)) C D)
        get : ∀ {k t u} (p : Member k ks) → Terms t u →
              Terms (Get on (slot (l p)) t) (Get on (slot (r p)) u)
        record′ : ∀ {A B js hs ts us} → Terms A B → Entries js hs ts us →
                  Terms (Rec on js A ts) (Rec on hs B us)

      data Entries : ∀ js hs → Fields (slots js) → Fields (slots hs) → Set where
        done : Entries [] [] end end
        entry : ∀ {k js hs t u ts us} (p : Member k ks) → Terms t u → Entries js hs ts us →
                Entries (slot (l p) ∷ js) (slot (r p) ∷ hs) (t ▹ ts) (u ▹ us)

    mutual
      renames : ∀ {t u} → Terms t u → term t ≡ u
      renames (ref _) = refl
      renames (level _) = refl
      renames (atom _) = refl
      renames (pi′ a b) rewrite renames a | renames b = refl
      renames (lam′ a b t) rewrite renames a | renames b | renames t = refl
      renames (app′ f x) rewrite renames f | renames x = refl
      renames (let′ a v t) rewrite renames a | renames v | renames t = refl
      renames empty = refl
      renames (field′ p a b) rewrite fits p | renames a | renames b = refl
      renames (get p t) rewrite fits p | renames t = refl
      renames (record′ {B = B} a es) rewrite renames a = fields es (λ js → Rec on js B)

      fields : ∀ {js hs ts us} → Entries js hs ts us → (make : ∀ is → Fields (slots is) → Term) →
               make (keys to js) (entries js ts) ≡ make hs us
      fields done make = refl
      fields (entry {u = u} p t es) make rewrite fits p | renames t =
        fields es (λ is vs → make (slot (r p) ∷ is) (u ▹ vs))

    data Contexts : Context → Context → Set where
      base : Contexts nil nil
      assume : ∀ {Γ Δ A B} → Contexts Γ Δ → Terms A B → Contexts (param Γ A) (param Δ B)
      define : ∀ {Γ Δ A B t u} → Contexts Γ Δ → Terms A B → Terms t u →
               Contexts (local Γ A t) (local Δ B u)

    aligned : ∀ {Γ Δ} → Contexts Γ Δ → context to Γ ≡ Δ
    aligned base = refl
    aligned (assume g a) rewrite aligned g | renames a = refl
    aligned (define g a v) rewrite aligned g | renames a | renames v = refl

    compare : ∀ {Γ Δ A B t u} → Contexts Γ Δ → Terms A B → Terms t u →
              verdict (replay Γ A t) ≡ verdict (replay Δ B u)
    compare {Γ} {A = A} {t = t} g a v rewrite sym (aligned g) | sym (renames a) | sym (renames v) =
      unchanged Γ A t

module Example where

  -- The first occurrence of key 20 moves from slot 2 to slot 0.
  xs = 10 ∷ 10 ∷ 20 ∷ []
  ys = 20 ∷ 10 ∷ []
  open Tables natEq xs ys

  into : Into xs ys
  into here = later here
  into (later here) = later here
  into (later (later here)) = here

  open Together xs (λ p → p) into
  row : Nat → Nat → Context
  row x y = param nil (RCons on x (U 0) (RCons on y (var 0) (RNil on)))

  read : Nat → Term
  read k = Get on k (var 0)

  dependent : verdict (replay (row 0 2) (read 0) (read 2)) ≡ verdict (replay (row 1 0) (read 1) (read 0))
  dependent = compare {(row 0 2)} {(row 1 0)} {read 0} {read 1} {read 2} {read 0}
    (assume base (field′ here (level 0) (field′ (later (later here)) (ref 0) empty)))
    (get here (ref 0)) (get (later (later here)) (ref 0))

  accepted : verdict (replay (row 0 2) (read 0) (read 2)) ≡ true
  accepted = refl

  stale : verdict (replay (row 1 0) (read 0) (read 0)) ≡ false
  stale = refl

  -- A stale projection can still type-check when the fields have the same type.
  pair : Nat → Nat → Context
  pair x y = param nil (RCons on x (U 0) (RCons on y (U 0) (RNil on)))

  firstKey : verdict (replay (pair 0 2) (U 0) (read 0)) ≡ true
  firstKey = refl
  otherKey : verdict (replay (pair 1 0) (U 0) (read 0)) ≡ true
  otherKey = refl
