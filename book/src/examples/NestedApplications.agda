{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module NestedApplications where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (_,_)
open import RawTerms true
open import RawConversion true using
  (Path; stop; _then_; append; stay; singleStep; confluent; meet; fromSteps; Both; both; equal; agrees; pick)
open import RawExchange true using
  (unchanged; instantiate; invert; by-order; reduces; follows; backwards)
open import RawDefinitions true using (Env; expand; atVariables; substAll; define; expandDischarged; dropRaised)
open import RawTyping true using (Valid; Row; Field; env; _⊢_∶_; subRow; subField; substitute)
open import LiteralExchange using (field-at)
open import RecordHeads using (assignment)
open import CheckedCodes using (encode; declaration)
open import NestedFields using (entry; contents)
open import DeclarationCode using (Code; Table; record′; index; unique; module Substitute)
open import DeclarationSteps using (singleCode)
open import NestedConversion using (Meets; join; push; toCodes; fromCodes; productParts)

reverse : ∀ {t u} → Meets t u → Meets u t
reverse (join l c p d r) = join r d (invert p) c l

-- The two reductions of the middle term need not agree on an endpoint.
compose : ∀ {t u v} → Meets t u → Meets u v → Meets t v
compose (join l c p d r) (join s e q f t) with confluent r s
... | meet _ a b with push d a | push e b
...   | _ , both i x | _ , both j y rewrite unique j i with fromCodes c f
  (follows (by-order p) (follows (reduces (fromSteps x))
      (follows (backwards (reduces (fromSteps y))) (by-order q))))
...     | join m g h k n = join (append l m) g h k (append t n)

-- Both parallel reduction and entry permutation can instantiate a body
-- and its argument together. Either path may finish first.
supply : ∀ {R : Term → Term → Set} → (∀ t → R t t) →
         (∀ {t u x y} → R t u → R x y → R (t [ x ]) (u [ y ])) →
         ∀ {t u x y} → Path R t u → Path R x y → Path R (t [ x ]) (u [ y ])
supply id put stop stop = stop
supply id put {t} stop (q then qs) = put (id t) q then supply id put {t} stop qs
supply id put {x = x} (p then ps) stop = put p (id x) then supply id put {x = x} ps stop
supply id put (p then ps) (q then qs) = put p q then supply id put ps qs

specialize : ∀ {B D x y} → Meets B D → Meets x y → Meets (B [ x ]) (D [ y ])
specialize (join l c p d r) (join s e q f t) =
  join (supply stay singleStep l s) (Substitute.term (singleCode e) c)
       (supply unchanged instantiate p q) (Substitute.term (singleCode f) d)
       (supply stay singleStep r t)

In : Env → Term → Term → Set
In E t u = Meets (sub (expand E) t) (sub (expand E) u)

-- The domains can differ in field order. Their result types may
-- project from the actual arguments, which may also differ in order.
call : ∀ {E A B C D x y} → In E (Pi A B) (Pi C D) → In E x y →
       Both (In E A C) (In E (B [ x ]) (D [ y ]))
call {E} {B = B} {D = D} {x} {y} p q with productParts p
... | both a b rewrite subSingle (expand E) B x | subSingle (expand E) D y = both a (specialize b q)

-- After expansion, the local slot is unused. Supplying a variable
-- removes that slot without assuming an inhabitant of its type.
discharge : ∀ {E v B D} → In (define E v) B D → In E (B [ v ]) (D [ v ])
discharge {E} {v} {B} {D} p
  rewrite sym (expandDischarged E v B) | sym (expandDischarged E v D)
  with specialize p (join stop (index {0}) stop index stop)
... | q rewrite dropRaised (var 0) (sub (expand E) (B [ v ]))
              | dropRaised (var 0) (sub (expand E) (D [ v ])) = q

-- Each side can have its own receiver and its own lookup derivation.
projected : ∀ {R S ks ls xs ys r s x y k A B} → Table R ks xs → Table S ls ys → Code r x → Code s y →
            Meets R S → Meets r s → Field on r k R A → Field on s k S B → Meets A B
projected {ys = ys} {x = x} {y} h g c d eq v a b with entry h c a | entry g d b
... | p , l | q , m with field-at (contents (toCodes (record′ h) (record′ g) eq)) p
...   | q′ , e rewrite agrees q′ q ys = fromCodes l m
  (follows (substAll (single x) e) (atVariables (single x) (single y)
     (λ { zero → toCodes c d v ; (suc _) → reduces equal }) (pick q ys)))

projection : ∀ {Γ R S ks ls i j r s k A B} → Valid Γ → Row on Γ ks R i → Row on Γ ls S j →
             Γ ⊢ r ∶ R → Γ ⊢ s ∶ S → In (env Γ) R S → In (env Γ) r s →
             Field on r k R A → Field on s k S B → In (env Γ) A B
projection {Γ} g h d r s e v p q
  with declaration (subRow (assignment g) h) | declaration (subRow (assignment g) d)
     | encode (substitute (assignment g) r) | encode (substitute (assignment g) s)
... | _ , a | _ , b | _ , c | _ , f =
  projected a b c f e v (subField (expand (env Γ)) p) (subField (expand (env Γ)) q)
