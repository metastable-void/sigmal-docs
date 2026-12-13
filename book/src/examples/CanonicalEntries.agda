{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module CanonicalEntries where

open import Agda.Builtin.Bool using (true)
open import RawTerms true
open import RawConversion true
open import RawExchange true hiding (same)
open import RawEquality true using (Decide; yes; no; termEq)
open import RawTyping true using (Valid; _⊢_∶_)
open import TypedExchange using (within; exchangeTyped)
open import EntrySort using (sort; literalOf; invariant; reorder)

-- Only resolved literal entries change places. Every other binder stays put.
finish : ∀ f → Fields (scopes f) → Term
finish (literal on ks) (R ▹ xs) = literalOf R (sort ks xs)
finish f xs = node f xs

finishPath : ∀ f xs → Permutes (node f xs) (finish f xs)
finishPath (literal on ks) (R ▹ xs) = reorder R ks xs
finishPath (universe _) _ = stop
finishPath (constant _) _ = stop
finishPath pi _ = stop
finishPath lam _ = stop
finishPath app _ = stop
finishPath def _ = stop
finishPath (project _ _) _ = stop
finishPath (rowEnd _) _ = stop
finishPath (rowField _ _) _ = stop

mutual
  canon : Term → Term
  canon (var i) = var i
  canon (node f ts) = finish f (canonFields ts)

  canonFields : ∀ {ds} → Fields ds → Fields ds
  canonFields end = end
  canonFields (t ▹ ts) = canon t ▹ canonFields ts

mutual
  reaches : ∀ t → Permutes t (canon t)
  reaches (var i) = stop
  reaches (node f xs) = append (insideFields (node f) node′ xs) (finishPath f (canonFields xs))

  insideFields : ∀ {ds} (wrap : Fields ds → Term) →
                 (∀ {xs ys} → Pairs xs ys → Across (wrap xs) (wrap ys)) →
                 ∀ xs → Permutes (wrap xs) (wrap (canonFields xs))
  insideFields wrap lift end = stop
  insideFields wrap lift (t ▹ ts) =
    append (within (λ x → wrap (x ▹ ts)) (λ h → lift (h ∥ unchanged-fields ts)) (reaches t))
           (insideFields (λ xs → wrap (canon t ▹ xs)) (λ h → lift (unchanged _ ∥ h)) ts)

commutes : ∀ {js ks} (s : Swap js ks) xs → canonFields (swap s xs) ≡ swap s (canonFields xs)
commutes (adjacent _) (_ ▹ _ ▹ _) = refl
commutes (after s) (_ ▹ xs) rewrite commutes s xs = refl

mutual
  respects : ∀ {t u} → Across t u → canon t ≡ canon u
  respects leaf = refl
  respects (node′ {f} p) = cong (finish f) (respectsFields p)
  respects (exchange {on} {ys = ys} s a p)
    rewrite respects a | respectsFields p | commutes s ys | invariant s (canonFields ys) = refl

  respectsFields : ∀ {ds} {xs ys : Fields ds} → Pairs xs ys → canonFields xs ≡ canonFields ys
  respectsFields nil = refl
  respectsFields (p ∥ ps) = cong₂ _▹_ (respects p) (respectsFields ps)

same : ∀ {t u} → Permutes t u → canon t ≡ canon u
same stop = refl
same (p then ps) = respects p ∙ same ps

check : ∀ t u → Decide (Permutes t u)
check t u with termEq (canon t) (canon u)
... | no n = no (λ p → n (same p))
... | yes eq with reaches t
...   | path rewrite eq = yes (append path (invert (reaches u)))

typed : ∀ {Γ t T} → Valid Γ → Γ ⊢ t ∶ T → Γ ⊢ canon t ∶ T
typed g t = exchangeTyped g t (reaches _)
