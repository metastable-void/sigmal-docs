{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module NestedFields where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawTerms true
open import RawConversion true using (Both; both; Select; first; skip; pick; pickWalk; keep; stay; _▸_; done;
  Steps; stop; _then_)
open import RawTyping true using (Field; head; next)
open import RawDefinitions true using (dropRaised; consSteps; parts; substAll; mapBoth; renameAll)
open import LiteralExchange using (Converts; meet-up-to-order; via; columns; sufficient; field-at;
  node′; unchanged; _∥_; nil; Permutes)
open import RecordReduction using (later-key; Distinct) renaming (empty to none′; extend to more)
open import RecordCorrespondence using (At)
open import LiteralAgreement using (Includes; agree)
open import DeclarationCode
open import DeclarationSteps using (singleCode; row)
open import NestedConversion using (Meets; join; toCodes; fromCodes)

-- Pinning before substitution and substituting a projection under the
-- receiver binder give the same two images for the innermost variables.
specialize : ∀ k x t → (sub (pin k) t [ x ]) ≡ (sub (liftS inner (single (Get on k x))) t [ x ])
specialize k x t = subSub (single x) (pin k) rhs (λ _ → refl) t ∙
  sym (subSub (single x) (liftS inner (single (Get on k x))) rhs same t)
  where
    rhs = λ i → sub (single x) (pin k i)
    same : ∀ i → sub (single x) (liftS inner (single (Get on k x)) i) ≡ rhs i
    same zero = refl
    same (suc zero) = dropRaised x (Get on k x)
    same (suc (suc i)) = refl

laterType : ∀ {ks j} (p : Select j ks) k x xs →
            (pick p (subFields (pin k) xs) [ x ]) ≡
            (pick p (subFields (liftS inner (single (Get on k x))) xs) [ x ])
laterType p k x xs
  rewrite sym (pickWalk terms (pin k) p xs refl)
        | sym (pickWalk terms (liftS inner (single (Get on k x))) p xs refl) = specialize k x (pick p xs)

entry : ∀ {R ks xs r x j A} → Table R ks xs → Code r x → Field on r j R A →
          Σ (Select j ks) (λ p → Code A (pick p xs [ x ]))
entry {x = x} (add n c d) t head = first refl n , original c
  where
    original : ∀ {A a} → Code A a → Code A (ren suc a [ x ])
    original {a = a} h rewrite dropRaised x a = h
entry {x = x} (add {k} {xs = xs} n c d) t (next f)
  with entry (Substitute.table (singleCode (plain read (t ∷′ empty))) d) t f
... | p , a rewrite sym (laterType p k x xs) = skip (later-key n p) p , a

lookup : ∀ {R ks xs r x j} → Table R ks xs → Code r x → (p : Select j ks) →
         Σ Term (λ A → Both (Field on r j R A) (Code A (pick p xs [ x ])))
lookup {x = x} (add {a = a} n c d) t (first refl _) rewrite dropRaised x a = _ , both head c
lookup {x = x} (add {k} {xs = xs} n c d) t (skip _ p)
  with lookup (Substitute.table (singleCode (plain read (t ∷′ empty))) d) t p
... | A , both f b rewrite laterType p k x xs = A , both (next f) b

contents : ∀ {ks ls xs ys} → Converts (mark ks xs) (mark ls ys) →
           Converts (Rec on ks (RNil on) xs) (Rec on ls (RNil on) ys)
contents eq with meet-up-to-order eq
... | via l h r with consSteps l | consSteps r
...   | parts _ a | parts _ b with columns h
...     | both _ (both _ p) = sufficient (via a p b)

-- The receiver can be any term with a code. Its two typings need
-- not coincide for this statement about raw conversion.
correspond : ∀ {R S ks ls xs ys r x j A} → Table R ks xs → Table S ls ys →
             Code r x → Meets R S → Field on r j R A →
             Σ Term (λ B → Both (Field on r j S B) (Meets A B))
correspond {x = x} h g t eq f with entry h t f
... | p , a with field-at (contents (toCodes (record′ h) (record′ g) eq)) p
...   | q , e with lookup g t q
...     | _ , both u b = _ , both u (fromCodes a b (substAll (single x) e))

-- In the converse direction the receiver must be fresh. Instantiating
-- both declarations at one particular literal could hide a dependency.
Maps : Term → Term → Set
Maps R S = ∀ {j A} → At R j A → Σ Term (λ B → Both (At S j B) (Meets A B))

generic : ∀ {R S ks ls xs ys} → Table R ks xs → Table S ls ys → Meets R S → Maps R S
generic h g p = correspond (Rename.table {suc} refl h) (Rename.table {suc} refl g) index
  (fromCodes (Rename.term {suc} refl (record′ h)) (Rename.term {suc} refl (record′ g))
             (renameAll suc (toCodes (record′ h) (record′ g) p)))

fresh : ∀ {j ks} (p : Select j ks) xs →
        (pick p (renFields (liftR inner suc) xs) [ var 0 ]) ≡ pick p xs
fresh p xs rewrite sym (pickWalk names (liftR inner suc) p xs refl) =
  subRen (single (var 0)) (liftR inner suc) var law (pick p xs) ∙ subId var (λ _ → refl) (pick p xs)
  where
    law : ∀ i → single (var 0) (liftR inner suc i) ≡ var i
    law zero = refl
    law (suc i) = refl

matches : ∀ {R S ks ls xs ys} → Table R ks xs → Table S ls ys → Maps R S → Includes ks xs ls ys
matches {xs = xs} {ys} h g f p with lookup (Rename.table {suc} refl h) (index {0}) p
... | A , both a c with f a
...   | B , both b eq with entry (Rename.table {suc} refl g) (index {0}) b
...     | q , d rewrite fresh p xs | fresh q ys = q , toCodes c d eq

distinct : ∀ {R ks xs} → Table R ks xs → Distinct ks
distinct blank = none′
distinct (add a _ t) = more a (distinct t)

assemble : ∀ {R S ks ls xs ys} → Table R ks xs → Table S ls ys → Maps R S → Maps S R → Meets R S
assemble h g f r = fromCodes (record′ h) (record′ g)
  (mapBoth (RCons on 0 (RNil on)) (λ p → keep (stay _ ▸ p ▸ done))
    (λ p → node′ (unchanged _ ∥ p ∥ nil))
    (agree (distinct h) (distinct g) (matches h g f) (matches g h r)))

-- A declaration can meet only a term that reduces to a declaration.
-- In particular, neither an ordinary literal nor a function can forge the wrapper.
data Exposes (t : Term) : Set where
  found : ∀ {R ks xs} → Steps t R → Table R ks xs → Exposes t

exposes : ∀ {R ks xs t} → Table R ks xs → Meets R t → Exposes t
exposes h (join ps a p b qs) = follow h ps a p b qs
  where
    detect : ∀ {A B t y c} → Permutes (RCons on 0 A B) c → Code y c → Steps t y → Exposes t
    detect stop (record′ g) r = found r g
    detect stop (plain () _) r
    detect (node′ (_ ∥ _ ∥ nil) then rest) d r = detect rest d r

    follow : ∀ {R ks xs t x y c d} → Table R ks xs → Steps R x → Code x c →
             Permutes c d → Code y d → Steps t y → Exposes t
    follow g stop e p f r rewrite unique e (record′ g) = detect p f r
    follow g (s then ss) e p f r with row g s
    ... | _ , both h _ = follow h ss e p f r
