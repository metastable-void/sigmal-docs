{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module EntrySort where

open import Agda.Builtin.Bool using (Bool; true; false)
open import RawTerms true
open import RawConversion true
open import LiteralExchange

-- Keep the relative order of repeated keys even on untyped input.
data Entries : Set where
  empty : Entries
  put : Nat → Term → Entries → Entries

_≤_ : Nat → Nat → Bool
zero ≤ j = true
suc i ≤ zero = false
suc i ≤ suc j = i ≤ j

data Order (i j : Nat) : Set where
  before : (i ≤ j) ≡ true → Order i j
  after′ : (i ≤ j) ≡ false → (j ≤ i) ≡ true → Order i j

order : ∀ i j → Order i j
order zero j = before refl
order (suc i) zero = after′ refl refl
order (suc i) (suc j) with order i j
... | before h = before h
... | after′ h r = after′ h r

different : ∀ i j → (i ≤ j) ≡ false → i ≡ j → Empty
different zero _ () _
different (suc i) (suc _) h refl = different i i h refl

opposite : ∀ i j → (i ≡ j → Empty) → (i ≤ j) ≡ true → (j ≤ i) ≡ false
opposite zero zero n h with n refl
... | ()
opposite zero (suc j) n h = refl
opposite (suc i) (suc j) n h = opposite i j (λ p → n (cong suc p)) h

transitive : ∀ i j k → (i ≤ j) ≡ true → (j ≤ k) ≡ true → (i ≤ k) ≡ true
transitive zero _ _ _ _ = refl
transitive (suc i) (suc j) (suc k) p q = transitive i j k p q

insert : Nat → Term → Entries → Entries
insert j a empty = put j a empty
insert j a (put k b xs) with j ≤ k
... | true = put j a (put k b xs)
... | false = put k b (insert j a xs)

-- Inserting distinct keys commutes, including into a list with duplicates.
commute-first : ∀ j k a b xs → (j ≤ k) ≡ true → (k ≤ j) ≡ false →
  insert j a (insert k b xs) ≡ insert k b (insert j a xs)
commute-first j k a b empty p q rewrite p | q = refl
commute-first j k a b (put i c xs) p q with order j i | order k i
... | before l | before r rewrite l | r | p | q | r = refl
... | before l | after′ r _ rewrite l | r | l | q | r = refl
... | after′ l _ | after′ r _ rewrite l | r | l = cong (put i c) (commute-first j k a b xs p q)
... | after′ l _ | before r with sym l ∙ transitive j k i p r
...   | ()

commute : ∀ j k a b xs → (j ≡ k → Empty) →
  insert j a (insert k b xs) ≡ insert k b (insert j a xs)
commute j k a b xs n with order j k
... | before p = commute-first j k a b xs p (opposite j k n p)
... | after′ p q = sym (commute-first k j b a xs q p)

sort : (ks : List Nat) → Fields (slots ks) → Entries
sort [] end = empty
sort (k ∷ ks) (x ▹ xs) = insert k x (sort ks xs)

invariant : ∀ {js ks} (s : Swap js ks) xs → sort js xs ≡ sort ks (swap s xs)
invariant (adjacent {ks = ks} n) (x ▹ y ▹ xs) = commute _ _ x y (sort ks xs) n
invariant (after {i} s) (x ▹ xs) = cong (insert i x) (invariant s xs)

keys : Entries → List Nat
keys empty = []
keys (put k _ xs) = k ∷ keys xs

values : (xs : Entries) → Fields (slots (keys xs))
values empty = end
values (put _ x xs) = x ▹ values xs

literalOf : Term → Entries → Term
literalOf R xs = Rec on (keys xs) R (values xs)

place : ∀ R k x xs → Permutes (literalOf R (put k x xs)) (literalOf R (insert k x xs))
place R k x empty = stop
place R k x (put j y ys) with order k j
... | before p rewrite p = stop
... | after′ p _ rewrite p =
  exchange (adjacent (different k j p)) (unchanged R) (unchanged-fields _) then
  prefix j y (place R k x ys)

reorder : ∀ R ks xs → Permutes (Rec on ks R xs) (literalOf R (sort ks xs))
reorder R [] end = stop
reorder R (k ∷ ks) (x ▹ xs) =
  append (prefix k x (reorder R ks xs)) (place R k x (sort ks xs))
