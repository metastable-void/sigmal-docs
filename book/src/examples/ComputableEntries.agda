{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ComputableEntries where

open import Agda.Primitive using (Setω)
open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawTerms true
open import RawConversion true using (Empty; Absent; miss; Select; first; skip; pick; pickWalk;
  _⇒_; step; singleStep; subStep; liftRelated; stay; atom; projectβ; stayFields)
open import RawExchange true using (backwards; reduces)
open import RawDefinitions true using (dropRaised)
open import RawTyping true using (Covers)
open import RecordReduction using (Distinct)
open import NestedInputs using (position)
open import NestedFields using (laterType)
open import DeclarationCode using (mark; pin)
open import RecordAccessibility using (SN; Children; passive; entries; _and_; noneLeft)
open import HeadExpansion using (read; expand)
open import RecordCandidates using (back)
open import CandidateRows using (module Inspect)
open import ComputableTypes using (Meaning)
open import CandidateUniverses using (S)
open import ComputableFunctions using (Has; given; normal; member; retag)
open import ComputableRows using (TableAt; meaning)

record Delivery (js : List Nat) (xs : Fields (slots js)) (k : Nat) (A : Term) : Setω where
  constructor delivered
  pattern
  field
    key : Select k js
    value : Has (pick key xs) A

Supplied : ∀ js → Fields (slots js) → Term → ∀ ks → Fields (slots ks) → Setω
Supplied js xs T ks ys = ∀ {k} (p : Select k ks) → Delivery js xs k (pick p ys [ Rec on js T xs ])

-- In the declared tail the preceding field is a projection. In the
-- initializer derivation it has already reduced to the selected value.
supply : ∀ {js xs T k A ks ys} (q : Select k js) → Has (pick q xs) A →
         Supplied js xs T ks (subFields (liftS inner (single (pick q xs))) ys) →
         Supplied js xs T (k ∷ ks) (ren suc A ▹ subFields (pin k) ys)
supply {js} {xs} {T} {A = A} q h f (first refl _) rewrite dropRaised (Rec on js T xs) A = delivered q h
supply {js} {xs} {T} {k} {ks = ks} {ys} q h f (skip _ p)
  rewrite laterType p k (Rec on js T xs) ys with f p
... | delivered key v = delivered key (retag (backwards (reduces (step change))) v)
  where
    r = Rec on js T xs
    a = single (Get on k r)
    b = single (pick q xs)
    change : (pick p (subFields (liftS inner a) ys) [ r ]) ⇒
             (pick p (subFields (liftS inner b) ys) [ r ])
    change rewrite sym (pickWalk terms (liftS inner a) p ys refl)
                 | sym (pickWalk terms (liftS inner b) p ys refl) =
      singleStep (subStep _ _ (liftRelated inner a b
        (λ { zero → projectβ q (stayFields xs) ; (suc _) → atom })) (stay (pick p ys))) (stay r)

Located : ∀ js → Fields (slots js) → Nat → Set
Located js xs k = Σ (Select k js) (λ p → SN (pick p xs))

collect : ∀ js xs → (∀ {k} → (Absent k js → Empty) → Located js xs k) → Children xs
collect [] end f = noneLeft
collect (j ∷ js) (x ▹ xs) f with f {j} (λ { (miss n _) → n refl })
... | skip n _ , _ with n refl
...   | ()
collect (j ∷ js) (x ▹ xs) f | first _ _ , n = n and collect js xs later
  where
    later : ∀ {k} → (Absent k js → Empty) → Located js xs k
    later p with f (λ { (miss _ a) → p a })
    ... | skip _ q , b = q , b
    ... | first _ a , _ with p a
    ...   | ()

tableValue : ∀ {n js xs T ks ys} → Distinct ks → Covers ks js → TableAt n ks ys →
             SN T → Supplied js xs T ks ys → Has (Rec on js T xs) (mark ks ys)
tableValue {n} {js} {xs} {T} {ks} {ys} distinct covers (_ , d) t f =
  given (meaning d) (Inspect.build d whole need)
  where
    locate : ∀ {k} → (Absent k js → Empty) → Located js xs k
    locate no with f (position distinct (λ a → no (covers a)))
    ... | delivered p v = p , normal v
    whole = passive (entries {ks = js}) (t and collect js xs locate)
    need : Inspect.Need {R = Meaning (S n)} {ks} ys (Rec on js T xs)
    need {D = D} p e with f p
    ... | delivered q v = back D (read q) (expand (read q) (whole and noneLeft) (normal v)) (member e v)
