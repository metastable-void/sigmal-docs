{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordAccessibility where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawTerms true
open import RawConversion true
open import WellFounded using (Acc; intro)
open import RecordConversion using (run; next; halt; advance)
open import RecordBudget using (Ready)
open import InitializerBudget using (beforeStep; Each; nil′; _∷′_; Below)

-- Only actual contractions count. Parallel steps include reflexive steps.
Terminates : ∀ {A : Set} → (A → A → Set) → A → Set
Terminates R = Acc (λ y x → R x y)

SN = Terminates One

Children : ∀ {ds} → Fields ds → Set
Children = Terminates OneField

after : ∀ {t u} → SN t → Seq t u → SN u
after n stop = n
after (intro _ h) (p then ps) = after (h _ p) ps

budget : ∀ {t} → SN t → Σ Nat (λ k → Ready (run k t))
budget {t} (intro _ h) with next t
... | halt _ = 0 , (λ ())
... | advance p with budget (h _ p)
...   | k , done′ = suc k , beforeStep p done′

noneLeft : Children end
noneLeft = intro _ (λ _ ())

-- Any contraction at one position can be made under the outer form.
under : ∀ {A B : Set} {R : A → A → Set} {S : B → B → Set} (f : A → B) →
        (∀ {x y} → R x y → S (f x) (f y)) → ∀ {x} → Terminates S (f x) → Terminates R x
under f lift (intro _ h) = intro _ (λ _ p → under f lift (h _ (lift p)))

all : ∀ {ds} (xs : Fields ds) → Children xs → Each SN xs
all end _ = nil′
all (_▹_ {d} t ts) h =
  under (λ x → _▹_ {d} x ts) here h ∷′ all ts (under (_▹_ {d} t) later h)

smaller : Below SN
smaller f xs h = all xs (under (node f) inside h)

infixr 6 _and_
_and_ : ∀ {d ds t} {ts : Fields ds} → SN t → Children ts → Children (_▹_ {d} t ts)
_and_ {d} {ds} {t} (intro _ h) = rest
  where
    rest : ∀ {xs : Fields ds} → Children xs → Children (_▹_ {d} t xs)
    rest b@(intro _ q) = intro _ λ where
      _ (here p) → h _ p and b
      _ (later p) → rest (q _ p)

data Passive : Form → Set where
  sort : ∀ {i} → Passive (universe i)
  arrow : Passive pi
  function : Passive lam
  empty : Passive (rowEnd on)
  column : ∀ {k} → Passive (rowField on k)
  entries : ∀ {ks} → Passive (literal on ks)

passive : ∀ {f xs} → Passive f → Children xs → SN (node f xs)
passive h (intro _ q) = intro _ (stepAt h q)
  where
    stepAt : ∀ {f xs} → Passive f → (∀ ys → OneField xs ys → Children ys) →
             ∀ u → One (node f xs) u → SN u
    stepAt h q _ (inside p) = passive h (q _ p)
    stepAt () _ _ contractApp
    stepAt () _ _ contractLet
    stepAt () _ _ (contractGet _)

-- Every contraction in a body survives substituting for its free variables.
mutual
  substOne : ∀ {t u} (σ : Sub) → One t u → One (sub σ t) (sub σ u)
  substOne σ (contractApp {t = t} {a}) rewrite subSingle σ t a = contractApp
  substOne σ (contractLet {v = v} {t}) rewrite subSingle σ t v = contractLet
  substOne σ (contractGet {xs = xs} p) rewrite pickWalk terms σ p xs refl = contractGet p
  substOne σ (inside p) = inside (substField σ p)

  substField : ∀ {ds} {xs ys : Fields ds} (σ : Sub) →
               OneField xs ys → OneField (subFields σ xs) (subFields σ ys)
  substField σ (here {d} p) = here (substOne (liftS d σ) p)
  substField σ (later p) = later (substField σ p)

beforeSub : ∀ σ {t} → SN (sub σ t) → SN t
beforeSub σ (intro _ h) = intro _ (λ _ p → beforeSub σ (h _ (substOne σ p)))
