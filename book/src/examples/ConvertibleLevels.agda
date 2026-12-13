{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ConvertibleLevels where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (_,_)
open import RawTerms true
open import RawConversion true using (U; both; stop; _then_)
open import RawTyping true using (env; local; subField)
open import RawDefinitions true using (expand; expandDischarged; dropRaised)
open import RawExchange true using (Permutes; node′; _∥_; nil; unchanged)
import DeclarationCode as D
open D using (Code; index; plain; record′; empty; _∷′_)
open import CheckedCodes using (module Encoding)
open import NestedApplications using (In; reverse; compose; specialize; projected)
open import NestedConversion using (join; universeLevels) renaming (productParts to domains)
open import NestedTyping
open import NestedTransport using (substitute)
open import NestedExpansion using (assignment; twice)
open import NestedPreservation using (many)
open import RelatedContexts
open Aligned
open import TableLevels using (levels)
import CodeParts as P
open P using (Tree; children; here; later; parts)
open Encoding In using (expandedTerm; expandedRow)

keys : ∀ {Γ R ks ls xs i} → Row on Γ ks R i → D.Table R ls xs → ks ≡ ls
keys emptyRow D.blank = refl
keys (column {k} _ _ t) (D.add _ _ u) = cong (k ∷_) (keys t u)

products : ∀ {A B C D} → Permutes A C → Permutes B D → Permutes (Pi A B) (Pi C D)
products stop stop = stop
products {A} stop (q then qs) = node′ (unchanged A ∥ q ∥ nil) then products stop qs
products {B = B} (p then ps) qs = node′ (p ∥ unchanged B ∥ nil) then products ps qs

apply : ∀ {Γ Δ A B C D x y} → Between Γ Δ (Pi A B) (Pi C D) → Between Γ Δ x y →
        Between Γ Δ (B [ x ]) (D [ y ])
apply {Γ} {Δ} {B = B} {D = D} {x} {y} h a with domains h
... | both _ eq rewrite subSingle (expand (env Γ)) B x | subSingle (expand (env Δ)) D y =
  specialize eq a

discharge : ∀ {Γ Δ A C v w B D} → Between (local Γ A v) (local Δ C w) B D →
            Between Γ Δ (B [ v ]) (D [ w ])
discharge {Γ} {Δ} {v = v} {w} {B} {D} h
  rewrite sym (expandDischarged (env Γ) v B) | sym (expandDischarged (env Δ) w D)
  with specialize h (join stop (index {0}) stop index stop)
... | q rewrite dropRaised (var 0) (sub (expand (env Γ)) (B [ v ]))
              | dropRaised (var 0) (sub (expand (env Δ)) (D [ w ])) = q

-- Compare the assigned types of two terms whose codes differ only by
-- entry order. Conversion cases peel a derivation at the same code.
agree : ∀ {Γ Δ t u T V a b} → P.Parts a b → Code t a → Code u b → Permutes a b →
        Tree a → Aligned Γ Δ → Γ ⊢ t ∶ T → Δ ⊢ u ∶ V → Between Γ Δ T V
agree P.rigid (plain D.atom empty) _ _ _ _ (table′ ()) _
agree P.blank (plain () _) _ _ _ _ _ _
agree P.variable′ index index _ _ h (variable′ p) (variable′ q) = types h p q
agree P.sort (plain D.sort empty) (plain D.sort empty) _ _ h (universe′ _) (universe′ _) = sortSelf
agree (P.product p q) (plain D.product (r ∷′ s ∷′ empty)) (plain D.product (t ∷′ u ∷′ empty))
  _ (children k) h (product a b) (product c d)
  with universeLevels (agree (parts p) r t p (k here) h a c)
     | universeLevels (agree (parts q) s u q (k (later here)) (assume h a c (compare h r t p)) b d)
... | refl | refl = sortSelf
agree (P.function p q) (plain D.function (a ∷′ b ∷′ _)) (plain D.function (c ∷′ d ∷′ _))
  _ _ h (lambda _ _ _) (lambda _ _ _) =
  compare h (plain D.product (a ∷′ b ∷′ empty)) (plain D.product (c ∷′ d ∷′ empty)) (products p q)
agree {Γ} {Δ} (P.call p q) (plain D.apply (a ∷′ b ∷′ empty)) (plain D.apply (c ∷′ d ∷′ empty))
  _ (children k) h (apply′ {A} {B} {a = x} f _) (apply′ {C} {D} {a = y} g _) =
  apply {Γ} {Δ} {A} {B} {C} {D} {x} {y} (agree (parts p) a c p (k here) h f g) (compare h b d q)
agree {Γ} {Δ} (P.local p q r) (plain D.bind (c ∷′ d ∷′ e ∷′ empty)) (plain D.bind (f ∷′ g ∷′ l ∷′ empty))
  _ (children k) h (let′ {A} {v} {B = B} a x t) (let′ {C} {w} {B = D} b y u) =
  discharge {Γ} {Δ} {A} {C} {v} {w} {B} {D}
    (agree (parts r) e l r (k (later (later here)))
      (define h a b x y (compare h c f p) (compare h d g q)) t u)
agree (P.annotated p) (plain D.value (c ∷′ _)) (plain D.value (d ∷′ _))
  _ _ h (literal′ {on} _ _ _ _ _) (literal′ {on} _ _ _ _ _) = compare h c d p
agree {Γ} {Δ} (P.read p) (plain D.read (c ∷′ empty)) (plain D.read (d ∷′ empty))
  _ (children k) h (get′ {on} r x a) (get′ {on} s y b)
  with expandedRow (left h) r | expandedRow (right h) s | expandedTerm (left h) x | expandedTerm (right h) y
... | _ , l | _ , m | _ , i | _ , j = projected l m i j
  (agree (parts p) c d p (k here) h x y) (compare h c d p)
  (subField (expand (env Γ)) a) (subField (expand (env Δ)) b)
agree (P.column p) c@(record′ {xs = xs} e) d@(record′ f) z (children k) h (table′ {on} r) (table′ {on} s)
  with keys r e | keys s f | k (later here)
... | refl | refl | children ks with levels (left h) (right h) r s e f p
  (λ i j a b l m q → universeLevels (agree (parts q) l m q (ks (later (P.atKey i xs)))
    (assume h (table′ r) (table′ s) (compare h c d z)) a b))
...   | refl = sortSelf
agree m c d z k h (convert p _ e) q = compose (reverse e) (agree m c d z k h p q)
agree m c d z k h p (convert q _ e) = compose (agree m c d z k h p q) e

-- Each conversion witness already gives the two finite paths. The
-- endpoints may still reduce, and the paths need not have equal length.
assigned : ∀ {Γ t u T V} → Valid Γ → Γ ⊢ t ∶ T → Γ ⊢ u ∶ V → In (env Γ) t u → In (env Γ) T V
assigned {Γ} {T = T} {V} g t u (join l c p d r)
  with agree (parts p) c d p (P.tree _) (same g)
    (many g (substitute (assignment g) t) l) (many g (substitute (assignment g) u) r)
... | eq rewrite twice (env Γ) T | twice (env Γ) V = eq

sameLevel : ∀ {Γ T V i j} → Valid Γ → Γ ⊢ T ∶ U i → Γ ⊢ V ∶ U j → In (env Γ) T V → i ≡ j
sameLevel g t u eq = universeLevels (assigned g t u eq)
