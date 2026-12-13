{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module LiteralAgreement where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawTerms true
open import RawConversion true
open import RawDefinitions true using (mapBoth)
open import LiteralExchange
open import RecordReduction using (Distinct; empty; extend; later-key)

-- A selector witnesses actual membership. Reducing projections alone
-- would let a stuck missing-key projection stand in for an entry.
Includes : ∀ js → Fields (slots js) → ∀ ks → Fields (slots ks) → Set
Includes js xs ks ys = ∀ {i} (p : Select i js) →
  Σ (Select i ks) (λ q → Converts (pick p xs) (pick q ys))

chainIn : ∀ {js ks ls xs ys zs} → Includes js xs ks ys → Includes ks ys ls zs → Includes js xs ls zs
chainIn f g p with f p
... | q , a with g q
...   | r , b = r , follows a b

tail : ∀ {k js ks x y xs ys} → Absent k js →
       Includes (k ∷ js) (x ▹ xs) (k ∷ ks) (y ▹ ys) → Includes js xs ks ys
tail n f p with f (skip (later-key n p) p)
... | skip _ q , a = q , a
... | first eq _ , _ with later-key n p eq
...   | ()

-- Move the selected entry to the front, keeping the rest in order.
preserve : ∀ {j js ks R S xs ys} → Permutes (Rec on js R xs) (Rec on ks S ys) →
           Absent j js → Absent j ks
preserve stop a = a
preserve (node′ (_ ∥ _) then ps) a = preserve ps a
preserve (exchange s _ _ then ps) a = preserve ps (absent s a)

data Front (k : Nat) (js : List Nat) (xs : Fields (slots js)) : Set where
  found : ∀ {ks y ys} → Absent k ks → Distinct ks →
          Permutes (Rec on js (RNil on) xs) (Rec on (k ∷ ks) (RNil on) (y ▹ ys)) →
          Front k js xs

bring : ∀ {k js} → Distinct js → Select k js → ∀ xs → Front k js xs
bring (extend a d) (first refl _) (x ▹ xs) = found a d stop
bring (extend {j} a d) (skip n p) (x ▹ xs) with bring d p xs
... | found b e h with preserve h a
...   | miss m c = found (miss n b) (extend c e)
  (append (prefix j x h) (exchange (adjacent m) (unchanged _) (unchanged-fields _) then stop))

prepend : ∀ {js ks R S xs ys} i v → Steps (Rec on js R xs) (Rec on ks S ys) →
          Steps (Rec on (i ∷ js) R (v ▹ xs)) (Rec on (i ∷ ks) S (v ▹ ys))
prepend i v stop = stop
prepend i v (keep (p ▸ ps) then rest) = keep (p ▸ stay v ▸ ps) then prepend i v rest

prefixEq : ∀ {js ks R S xs ys} i v → Converts (Rec on js R xs) (Rec on ks S ys) →
           Converts (Rec on (i ∷ js) R (v ▹ xs)) (Rec on (i ∷ ks) S (v ▹ ys))
prefixEq i v c with meet-up-to-order c
... | via l p r with shape l | shape r
...   | stays _ _ | stays _ _ = sufficient (via (prepend i v l) (prefix i v p) (prepend i v r))

combineHead : ∀ {k js ks x y xs ys} → Absent k js →
              Includes (k ∷ js) (x ▹ xs) (k ∷ ks) (y ▹ ys) →
              Converts (Rec on js (RNil on) xs) (Rec on ks (RNil on) ys) →
              Converts (Rec on (k ∷ js) (RNil on) (x ▹ xs)) (Rec on (k ∷ ks) (RNil on) (y ▹ ys))
combineHead {k} {js} {xs = xs} a f c with f (first refl a)
... | first _ _ , h = follows (mapBoth (λ v → Rec on (k ∷ js) (RNil on) (v ▹ xs))
  (λ p → keep (stay _ ▸ p ▸ stayFields _)) (λ p → node′ (unchanged _ ∥ p ∥ unchanged-fields _)) h)
  (prefixEq k _ c)
... | skip n _ , _ with n refl
...   | ()

agree : ∀ {js ks xs ys} → Distinct js → Distinct ks → Includes js xs ks ys → Includes ks ys js xs →
        Converts (Rec on js (RNil on) xs) (Rec on ks (RNil on) ys)
agree {xs = end} {end} empty empty f g = reduces equal
agree empty (extend a _) f g with g (first refl a)
... | () , _
agree {xs = x ▹ xs} {ys} (extend a d) e f g with f (first refl a)
... | p , _ with bring e p ys
...   | found b h perm with by-order perm
...     | q = follows (combineHead a l (agree d h (tail a l) (tail b r))) (backwards q)
  where
    l = chainIn f (field-at q)
    r = chainIn (field-at (backwards q)) g
