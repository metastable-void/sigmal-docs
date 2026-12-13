{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module LiteralExchange where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawTerms true
open import RawConversion true
open import RecordReduction using (variable-only; Plain; PlainFields; closed)

open import RawExchange true public

-- Lift a path past an entry that keeps its position.
prefix : ∀ {js ks R S xs ys} i v → Permutes (Rec on js R xs) (Rec on ks S ys) →
         Permutes (Rec on (i ∷ js) R (v ▹ xs)) (Rec on (i ∷ ks) S (v ▹ ys))
prefix i v stop = stop
prefix i v (node′ (p ∥ ps) then rest) = node′ (p ∥ unchanged v ∥ ps) then prefix i v rest
prefix i v (exchange s p ps then rest) =
  exchange (after s) p (unchanged v ∥ ps) then prefix i v rest

no-eta : ∀ {i ks R xs} → Converts (var i) (Rec on ks R xs) → Empty
no-eta eq with meet-up-to-order eq
... | via a h b rewrite variable-only a | fixed h = RecordReduction.no-variable b

-- A forward reduction from a literal preserves every key and the annotation position.
data FromLiteral (ks : List Nat) (R : Term) (xs : Fields (slots ks)) : Term → Set where
  stays : ∀ {S ys} → Steps R S → (∀ {k} (p : Select k ks) → Steps (pick p xs) (pick p ys)) →
          FromLiteral ks R xs (Rec on ks S ys)

shape : ∀ {ks R xs t} → Steps (Rec on ks R xs) t → FromLiteral ks R xs t
shape stop = stays stop (λ _ → stop)
shape (keep (p ▸ ps) then rest) with shape rest
... | stays a b = stays (p then a) (λ k → pickStep k ps then b k)

annotation-path : ∀ {js ks R S xs ys} → Permutes (Rec on js R xs) (Rec on ks S ys) → Permutes R S
annotation-path stop = stop
annotation-path (node′ (h ∥ _) then more) = h then annotation-path more
annotation-path (exchange _ h _ then more) = h then annotation-path more

fields : ∀ {k js ks R S xs ys} → Permutes (Rec on js R xs) (Rec on ks S ys) →
         (p : Select k js) → Σ (Select k ks) (λ q → Permutes (pick p xs) (pick q ys))
fields stop p = p , stop
fields (node′ (_ ∥ h) then more) p with fields more p
... | q , ps = q , (chosen p h then ps)
fields (exchange {ys = zs} s _ h then more) p with fields more (move s p)
... | q , ps rewrite same s p zs = q , (chosen p h then ps)

annotations : ∀ {js ks R S xs ys} → Converts (Rec on js R xs) (Rec on ks S ys) → Converts R S
annotations eq with meet-up-to-order eq
... | via a h b with shape a | shape b
...   | stays l _ | stays r _ = sufficient (via l (annotation-path h) r)

field-at : ∀ {k js ks R S xs ys} → Converts (Rec on js R xs) (Rec on ks S ys) →
           (p : Select k js) → Σ (Select k ks) (λ q → Converts (pick p xs) (pick q ys))
field-at eq p with meet-up-to-order eq
... | via a h b with shape a | shape b
...   | stays _ l | stays _ r with fields h p
...     | q , ps = q , sufficient (via (l p) ps (r q))

-- Exchange adds no equalities between terms of the function fragment.
mutual
  inert : ∀ {t u} → Plain t → Across t u → t ≡ u
  inert _ leaf = refl
  inert (both _ ps) (node′ h) rewrite inert-fields ps h = refl
  inert (both () _) (exchange _ _ _)

  inert-fields : ∀ {ds} {xs ys : Fields ds} → PlainFields xs → Pairs xs ys → xs ≡ ys
  inert-fields _ nil = refl
  inert-fields (both p ps) (h ∥ hs) rewrite inert p h | inert-fields ps hs = refl

fixed-plain : ∀ {t u} → Plain t → Permutes t u → t ≡ u
fixed-plain p stop = refl
fixed-plain p (h then hs) with inert p h
... | refl = fixed-plain p hs

remains : ∀ {t u} → Plain t → Seq t u → Plain u
remains p stop = p
remains p (r then rs) = remains (closed p r) rs

conservative : ∀ {t u} → Plain t → Plain u → Converts t u →
               Join (Path RecordReduction.PlainStep) t u
conservative p q eq with meet-up-to-order eq
... | via a h b with fixed-plain (remains p (ordinarySteps a)) h
...   | refl = meet _ (RecordReduction.restrict p (ordinarySteps a))
                       (RecordReduction.restrict q (ordinarySteps b))

module Example where
  A = Rec on (0 ∷ 1 ∷ []) (var 2) (var 0 ▹ var 1 ▹ end)
  B = Rec on (1 ∷ 0 ∷ []) (var 2) (var 1 ▹ var 0 ▹ end)
  wrong = Rec on (1 ∷ 0 ∷ []) (var 2) (var 0 ▹ var 1 ▹ end)

  together : Across A B
  together = exchange (adjacent (λ ())) leaf (leaf ∥ leaf ∥ nil)

  -- Substitution copies the same argument into the annotation and the initializer.
  copy : Term → Term
  copy x = Rec on (2 ∷ []) (App (var 3) x) (x ▹ end)
  body = Rec on (2 ∷ []) (App (var 4) (var 0)) (var 0 ▹ end)

  duplicated : Across (copy A) (copy B)
  duplicated = instantiate {body} {body} (unchanged body) together

  distinct : Converts (var 0) (var 1) → Empty
  distinct eq with meet-up-to-order eq
  ... | via a h b rewrite variable-only a | variable-only b with fixed h
  ...   | ()

  names-only : Converts A wrong → Empty
  names-only eq with field-at eq (first refl (miss (λ ()) none))
  ... | first () _ , _
  ... | skip _ (first _ _) , p = distinct p
