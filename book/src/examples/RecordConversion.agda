{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordConversion where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Nat using (_+_)
open import RawTerms true
open import RawConversion true
open import RawExchange true using
  (Converts; reduces; follows; backwards; Permutes; via; meet-up-to-order; sufficient)
open import RawDefinitions true using (In; expand; fullExpansion; fromFull)
open import RawEquality true using (Decide; Judgment; yes; no; incomplete; natEq; formEq)
import CanonicalEntries as Order

absent : ∀ k ks → Decide (Absent k ks)
absent k [] = yes none
absent k (j ∷ ks) with natEq k j
... | yes p = no (λ { (miss n _) → n p })
... | no n with absent k ks
...   | yes a = yes (miss n a)
...   | no b = no (λ { (miss _ a) → b a })

select : ∀ k ks → Decide (Select k ks)
select k [] = no (λ ())
select k (j ∷ ks) with natEq k j
... | yes p with absent k ks
...   | yes a = yes (first p a)
...   | no n = no (λ { (first _ a) → n a ; (skip q _) → q p })
select k (j ∷ ks) | no n with select k ks
...   | yes p = yes (skip n p)
...   | no b = no (λ { (first p _) → n p ; (skip _ p) → b p })

-- A failed search rules out a step at every position.
Normal : ∀ {A : Set} → (A → A → Set) → A → Set
Normal R x = ∀ {y} → R x y → Empty

data Next {A : Set} (R : A → A → Set) (x : A) : Set where
  advance : ∀ {y} → R x y → Next R x
  halt : Normal R x → Next R x

keys : Form → List Nat
keys (literal _ ks) = ks
keys _ = []

root : ∀ f ts → Normal OneField ts → Next One (node f ts)
root (universe _) end n = halt (λ { (inside s) → n s })
root (constant _) end n = halt (λ { (inside s) → n s })
root pi ts n = halt (λ { (inside s) → n s })
root lam ts n = halt (λ { (inside s) → n s })
root (literal _ _) ts n = halt (λ { (inside s) → n s })
root (rowEnd _) ts n = halt (λ { (inside s) → n s })
root (rowField _ _) ts n = halt (λ { (inside s) → n s })
root def (_ ▹ _ ▹ _ ▹ end) _ = advance contractLet
root app (var _ ▹ _ ▹ end) n = halt (λ { (inside s) → n s })
root app (node f xs ▹ a ▹ end) n with formEq f lam
... | no b = halt (λ { contractApp → b refl ; (inside s) → n s })
... | yes refl with xs
...   | _ ▹ _ ▹ _ ▹ end = advance contractApp
root (project _ _) (var _ ▹ end) n = halt (λ { (inside s) → n s })
root (project _ k) (node f xs ▹ end) n with select k (keys f)
... | no b = halt (λ { (contractGet p) → b p ; (inside s) → n s })
... | yes p with f | xs
...   | literal _ _ | _ ▹ _ = advance (contractGet p)

mutual
  next : ∀ t → Next One t
  next (var _) = halt (λ ())
  next (node f xs) with nextFields xs
  ... | advance p = advance (inside p)
  ... | halt n = root f xs n

  nextFields : ∀ {ds} (xs : Fields ds) → Next OneField xs
  nextFields end = halt (λ ())
  nextFields (x ▹ xs) with next x
  ... | advance p = advance (here p)
  ... | halt n with nextFields xs
  ...   | advance p = advance (later p)
  ...   | halt m = halt (λ { (here p) → n p ; (later p) → m p })

still : ∀ {t u} → Normal One t → Seq t u → u ≡ t
still n stop = refl
still n (s then _) with n s
... | ()

-- Only refutation needs both endpoints to be normal.
agree : ∀ {t u x y} → Steps t x → Steps u y → Permutes x y → Converts t u
agree a b p = sufficient (via a p b)

necessary : ∀ {t u x y} → Steps t x → Steps u y → Normal One x → Normal One y →
            Converts t u → Permutes x y
necessary a b n m eq with meet-up-to-order
  (follows (backwards (reduces (fromSteps a))) (follows eq (reduces (fromSteps b))))
... | via l h r rewrite still n (ordinarySteps l) | still m (ordinarySteps r) = h

data Result (t : Term) : Set where
  exhausted : Result t
  answer : ∀ x → Steps t x → Normal One x → Result t

prepend : ∀ {t u} → One t u → Result u → Result t
prepend p exhausted = exhausted
prepend p (answer x ps n) = answer x (parallel p then ps) n

run : Nat → ∀ t → Result t
run fuel t with next t
... | halt n = answer t stop n
run zero t | advance p = exhausted
run (suc fuel) t | advance {u} p = prepend p (run fuel u)

data Limit : Set where
  unfinished : Limit

compare : ∀ Γ t u → Result (sub (expand Γ) t) → Result (sub (expand Γ) u) →
          Judgment Limit (In Γ t u)
compare Γ t u exhausted _ = incomplete unfinished
compare Γ t u (answer _ _ _) exhausted = incomplete unfinished
compare Γ t u (answer x a n) (answer y b m) with Order.check x y
... | yes p = yes (fromFull (agree a b p))
... | no f = no (λ e → f (necessary a b n m (fullExpansion e)))

check : Nat → ∀ Γ t u → Judgment Limit (In Γ t u)
check fuel Γ t u = compare Γ t u (run fuel (sub (expand Γ) t)) (run fuel (sub (expand Γ) u))

extend : ∀ fuel extra t → (run fuel t ≡ exhausted → Empty) →
         run (fuel + extra) t ≡ run fuel t
extend fuel extra t done′ with next t
... | halt n = refl
extend zero extra t done′ | advance p with done′ refl
... | ()
extend (suc fuel) extra t done′ | advance {u} p =
  cong (prepend p) (extend fuel extra u (λ e → done′ (cong (prepend p) e)))

stable : ∀ fuel extra Γ t u → (check fuel Γ t u ≡ incomplete unfinished → Empty) →
         check (fuel + extra) Γ t u ≡ check fuel Γ t u
stable fuel extra Γ t u ok = cong₂ (compare Γ t u)
    (extend fuel extra _ (λ p → ok (cong (λ x → compare Γ t u x right) p)))
    (extend fuel extra _ (λ p → ok (cong (compare Γ t u left) p ∙ timeout left)))
  where
    left = run fuel (sub (expand Γ) t)
    right = run fuel (sub (expand Γ) u)
    timeout : ∀ x → compare Γ t u x exhausted ≡ incomplete unfinished
    timeout exhausted = refl
    timeout (answer _ _ _) = refl

module Example where
  open import LiteralExchange using ()
  open LiteralExchange.Example using (A; B; wrong)
  open import RawDefinitions true using (empty; define)

  data Verdict : Set where matches differs pending : Verdict
  result : ∀ {P} → Judgment Limit P → Verdict
  result (yes _) = matches
  result (no _) = differs
  result (incomplete _) = pending

  nested : result (check 0 empty (Lam (U 0) A (var 0)) (Lam (U 0) B (var 0))) ≡ matches
  nested = refl

  annotation : result (check 0 empty (Rec on [] A end) (Rec on [] wrong end)) ≡ differs
  annotation = refl

  local : result (check 0 (define empty A) (var 0) (ren suc B)) ≡ matches
  local = refl

  call = App (Lam (var 2) (var 3) (var 0)) (Get on 0 B)
  short : result (check 1 empty call (var 0)) ≡ pending
  short = refl
  enough : result (check 2 empty call (var 0)) ≡ matches
  enough = refl
  other : result (check 2 empty call (var 1)) ≡ differs
  other = refl

  -- No projection step is available for an ambiguous key.
  dup = Rec on (1 ∷ 0 ∷ 1 ∷ []) (var 3) (var 1 ▹ var 0 ▹ var 2 ▹ end)
  sorted = Rec on (0 ∷ 1 ∷ 1 ∷ []) (var 3) (var 0 ▹ var 1 ▹ var 2 ▹ end)
  reversed = Rec on (0 ∷ 1 ∷ 1 ∷ []) (var 3) (var 0 ▹ var 2 ▹ var 1 ▹ end)
  stable-order : result (check 0 empty dup sorted) ≡ matches
  stable-order = refl
  duplicate-order : result (check 0 empty dup reversed) ≡ differs
  duplicate-order = refl
  ambiguous : result (check 0 empty (Get on 1 dup) (var 1)) ≡ differs
  ambiguous = refl
  missing : result (check 0 empty (Get on 2 dup) (var 0)) ≡ differs
  missing = refl
