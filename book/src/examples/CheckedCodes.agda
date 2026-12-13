{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module CheckedCodes where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawTerms true
open import RawConversion true using (Empty; Absent; none; miss; Select; first; skip; pick; U)
open import RawTyping true using (_⊢_∶_; variable′; universe′; product; lambda; apply′; let′;
  convert; table′; literal′; get′; Row; emptyRow; column; Entries; complete; value; subRow; argument)
open import RawEquality true using (yes; no; natEq)
open import DeclarationCode renaming (product to product′; value to literalCode)

Encoded : Term → Set
Encoded t = Σ Term (Code t)

Located : ∀ js → Fields (slots js) → Nat → Set
Located js xs k = Σ (Select k js) (λ p → Encoded (pick p xs))

-- The initializer derivations come in declaration order. Recover them
-- in literal order using the unique position of each key.
gather : ∀ js xs → (∀ {k} → (Absent k js → Empty) → Located js xs k) →
         Σ (Fields (slots js)) (Codes xs)
gather [] end f = end , empty
gather (j ∷ js) (x ▹ xs) f with f {j} (λ { (miss n _) → n refl })
... | skip n _ , _ with n refl
...   | ()
gather (j ∷ js) (x ▹ xs) f | first _ _ , u , h with gather js xs later
  where
    later : ∀ {k} → (Absent k js → Empty) → Located js xs k
    later p with f (λ { (miss _ a) → p a })
    ... | skip _ q , b = q , b
    ... | first _ a , _ with p a
    ...   | ()
... | ys , hs = u ▹ ys , h ∷′ hs

mutual
  encode : ∀ {Γ t T} → Γ ⊢ t ∶ T → Encoded t
  encode (variable′ p) = _ , index
  encode (universe′ i) = _ , plain sort empty
  encode (product a b) with encode a | encode b
  ... | _ , p | _ , q = _ , plain product′ (p ∷′ q ∷′ empty)
  encode (lambda a b t) with encode a | encode b | encode t
  ... | _ , p | _ , q | _ , r = _ , plain function (p ∷′ q ∷′ r ∷′ empty)
  encode (apply′ f x) with encode f | encode x
  ... | _ , p | _ , q = _ , plain apply (p ∷′ q ∷′ empty)
  encode (let′ a x t) with encode a | encode x | encode t
  ... | _ , p | _ , q | _ , r = _ , plain bind (p ∷′ q ∷′ r ∷′ empty)
  encode (convert p _ _) = encode p
  encode (table′ {on} h) with declaration h
  ... | _ , d = _ , record′ d
  encode (literal′ {on} {js = js} {xs} h t _ c es)
    with encode t | gather js xs (λ p → locate h es (λ a → p (c a)))
  ... | _ , a | _ , ps = _ , plain literalCode (a ∷′ ps)
  encode (get′ {on} _ r _) with encode r
  ... | _ , p = _ , plain read (p ∷′ empty)

  declaration : ∀ {Γ ks R i} → Row on Γ ks R i → Σ (Fields (slots ks)) (Table R ks)
  declaration emptyRow = end , blank
  declaration (column n a b) with encode a | declaration b
  ... | _ , p | _ , q = _ , add n p q

  locate : ∀ {Γ ks R i js xs k} → Row on Γ ks R i → Entries on Γ js xs R →
           (Absent k ks → Empty) → Located js xs k
  locate emptyRow complete f with f none
  ... | ()
  locate {k = k} (column {j} _ _ d) (value p v rest) f with natEq k j
  ... | yes refl = p , encode v
  ... | no n = locate (subRow (argument v) d) rest (λ a → f (miss n a))
