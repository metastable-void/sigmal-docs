{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module FiniteSums where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _<_; _-_)
open import Agda.Builtin.Bool using (true; false)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import FunctionTerms using (_≡_; refl; cong; sym; _∙_)
open import FunctionConversion using (Empty)
open import FunctionNormalization using (absurd)
open import JointLevelComparison using (Either; left; right)

data Layout : Set where
  single : Layout
  double : Layout → Layout
  plus : Layout → Layout → Layout

size : Layout → Nat
size single = 1
size (double x) = 2 * size x
size (plus x y) = size x + size y

bits : Nat → Layout
bits zero = single
bits (suc n) = double (bits n)

octet = bits 8
lower = plus (bits 15) (plus (bits 14) (plus (bits 12) (bits 11)))
upper = plus (bits 13) (bits 20)

-- The numeric interpretation fixes the significance of the leading choice.
record Block (n : Nat) : Set₁ where
  constructor block
  field
    Tree : Set
    rank : Tree → Nat
    small : ∀ t → (rank t < n) ≡ true
    build : ∀ x → (x < n) ≡ true → Σ Tree λ t → rank t ≡ x
    unique : ∀ t u → rank t ≡ rank u → t ≡ u
open Block

one : Block 1
one = block ⊤ (λ _ → 0) (λ _ → refl) get (λ { tt tt _ → refl })
  where
    get : ∀ x → (x < 1) ≡ true → Σ ⊤ λ _ → zero ≡ x
    get zero _ = tt , refl
    get (suc _) ()

shift : ∀ a b x → (a + x < a + b) ≡ (x < b)
shift zero b x = refl
shift (suc a) b x = shift a b x

extend : ∀ a b x → (x < a) ≡ true → (x < a + b) ≡ true
extend zero b x ()
extend (suc a) b zero _ = refl
extend (suc a) b (suc x) p = extend a b x p

offset : ∀ a x → (x < a) ≡ false → a + (x - a) ≡ x
offset zero x _ = refl
offset (suc a) zero ()
offset (suc a) (suc x) p = cong suc (offset a x p)

higher : ∀ a b x → (x < a) ≡ false → (x < a + b) ≡ true → (x - a < b) ≡ true
higher a b x p q = sym (shift a b (x - a)) ∙ (cong (_< a + b) (offset a x p) ∙ q)

cancel : ∀ a {b c} → a + b ≡ a + c → b ≡ c
cancel zero eq = eq
cancel (suc a) eq = cancel a (cong pred eq)
  where
    pred : Nat → Nat
    pred zero = 0
    pred (suc x) = x

apart : ∀ a x y → (x < a) ≡ true → x ≡ a + y → Empty
apart zero x y () eq
apart (suc a) zero y p ()
apart (suc a) (suc x) y p eq = apart a x y p (cancel 1 eq)

above : ∀ a {b} (t : Block b) x → (x < a) ≡ false → (x < a + b) ≡ true →
        Σ (Tree t) λ j → a + rank t j ≡ x
above a {b} t x p q with build t (x - a) (higher a b x p q)
... | j , e = j , (cong (a +_) e ∙ offset a x p)

sum : ∀ {m n} → Block m → Block n → Block (m + n)
sum {m} {n} a b = block T value bound get injective
  where
    T = Either (Tree a) (Tree b)
    value : T → Nat
    value (left x) = rank a x
    value (right y) = m + rank b y

    bound : ∀ t → (value t < m + n) ≡ true
    bound (left x) = extend m n _ (small a x)
    bound (right y) = shift m n _ ∙ small b y

    get : ∀ x → (x < m + n) ≡ true → Σ T λ t → value t ≡ x
    get x p with x < m in lo
    ... | true = let i = build a x lo in left (fst i) , snd i
    ... | false = let j = above m b x lo p in right (fst j) , snd j

    injective : ∀ t u → value t ≡ value u → t ≡ u
    injective (left x) (left y) e = cong left (unique a x y e)
    injective (right x) (right y) e = cong right (unique b x y (cancel m e))
    injective (left x) (right y) e = absurd (apart m _ _ (small a x) e)
    injective (right x) (left y) e = absurd (apart m _ _ (small a y) (sym e))

twice : ∀ n → n + n ≡ 2 * n
twice n = cong (n +_) (plusZero n)
  where
    plusZero : ∀ k → k ≡ k + 0
    plusZero zero = refl
    plusZero (suc k) = cong suc (plusZero k)

-- Only the bound proofs need the equation. Computing a digit must not traverse it.
resize : ∀ {n m} → n ≡ m → Block n → Block m
resize p a = block (Tree a) (rank a)
  (λ x → cong (rank a x <_) (sym p) ∙ small a x)
  (λ x q → build a x (cong (x <_) p ∙ q)) (unique a)

model : ∀ t → Block (size t)
model single = one
model (double x) = resize (twice (size x)) (sum (model x) (model x))
model (plus x y) = sum (model x) (model y)
