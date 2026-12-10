{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ComparisonEvidence where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; nothing; just)

record Sound (A : Set) : Set where
  field
    equal : A → A → Bool
    sound : ∀ x y → equal x y ≡ true → x ≡ y

open Sound

-- Keep the equality between the original call and the branch constructor.
recognize : ∀ {A} (d : Sound A) (x y : A) → Maybe (x ≡ y)
recognize d x y = branch (equal d x y) refl
  where
    branch : ∀ b → equal d x y ≡ b → Maybe (x ≡ y)
    branch true yes = just (sound d x y yes)
    branch false _ = nothing

-- A caller can require this extra law for its chosen operation.
data Empty : Set where

rules-out-at : ∀ {A} (d : Sound A) {x y} → equal d y y ≡ true →
               equal d x y ≡ false → x ≡ y → Empty
rules-out-at d {y = y} self miss refl with equal d y y | self | miss
... | true  | _  | ()
... | false | () | _

rules-out : ∀ {A} (d : Sound A) → (∀ x → equal d x x ≡ true) →
            ∀ {x y} → equal d x y ≡ false → x ≡ y → Empty
rules-out d reflexive {y = y} = rules-out-at d (reflexive y)

data Key : Set where
  size capacity : Key

-- This dictionary recognizes only size compared with itself.
sizeOnly : Sound Key
equal sizeOnly size size = true
equal sizeOnly size capacity = false
equal sizeOnly capacity _ = false
sound sizeOnly size size _ = refl
sound sizeOnly size capacity ()
sound sizeOnly capacity _ ()

size-hit : recognize sizeOnly size size ≡ just refl
size-hit = refl

different : recognize sizeOnly size capacity ≡ nothing
different = refl

miss-at-equal-keys : recognize sizeOnly capacity capacity ≡ nothing
miss-at-equal-keys = refl

-- Always returning true satisfies the Boolean signature alone.
alwaysTrue : Key → Key → Bool
alwaysTrue _ _ = true

false-positive : (∀ x y → alwaysTrue x y ≡ true → x ≡ y) → Empty
false-positive claim with claim size capacity refl
... | ()
