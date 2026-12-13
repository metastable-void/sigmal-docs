{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module CheckedCodes where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawTerms true
open import RawConversion true using (Empty; Absent; none; miss; Select; first; skip; pick; U)
open import RawTyping true using (module Judgments; env; Lookup; hereP; hereD; skipP; skipD)
open import RawDefinitions true using (Env; In; expand)
open import DeclarationSteps using (singleCode)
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

module Encoding (Conversion : Env → Term → Term → Set) where
  open Judgments Conversion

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
      with declaration h
    ... | _ , d with encode t | gather js xs (λ p → locate d es (λ a → p (c a)))
    ...   | _ , a | _ , ps = _ , plain literalCode (a ∷′ ps)
    encode (get′ {on} _ r _) with encode r
    ... | _ , p = _ , plain read (p ∷′ empty)

    declaration : ∀ {Γ ks R i} → Row on Γ ks R i → Σ (Fields (slots ks)) (Table R ks)
    declaration emptyRow = end , blank
    declaration (column n a b) with encode a | declaration b
    ... | _ , p | _ , q = _ , add n p q

    locate : ∀ {Γ ks R ys js xs k} → Table R ks ys → Entries on Γ js xs R →
             (Absent k ks → Empty) → Located js xs k
    locate blank complete f with f none
    ... | ()
    locate {k = k} (add {j} _ _ d) (value p v rest) f with natEq k j
    ... | yes refl = p , encode v
    ... | no n with encode v
    ...   | _ , w = locate (Substitute.table (singleCode w) d) rest (λ a → f (miss n a))

  -- Transparent definitions are acyclic. Expand each initializer
  -- with the codes of the preceding entries before weakening it.
  expansion : ∀ {Γ} → Valid Γ → Σ Sub (Related (expand (env Γ)))
  expansion nil✓ = var , (λ _ → index)
  expansion (param✓ g _) with expansion g
  ... | σ , h = liftS inner σ , extend inner h
  expansion (local✓ g _ t) with expansion g | encode t
  ... | σ , h | v , c = consSub (ren suc (sub σ v)) (λ i → ren suc (σ i)) ,
    (λ { zero → Rename.term {suc} refl (Substitute.term h c)
       ; (suc i) → Rename.term {suc} refl (h i) })

  expandCode : ∀ {Γ t} → Valid Γ → Encoded t → Encoded (sub (expand (env Γ)) t)
  expandCode g (_ , c) with expansion g
  ... | _ , h = _ , Substitute.term h c

  expandedTerm : ∀ {Γ t T} → Valid Γ → Γ ⊢ t ∶ T → Encoded (sub (expand (env Γ)) t)
  expandedTerm g t = expandCode g (encode t)

  expandedRow : ∀ {Γ ks R i} → Valid Γ → Row on Γ ks R i →
                Σ (Fields (slots ks)) (Table (sub (expand (env Γ)) R) ks)
  expandedRow g r with expansion g | declaration r
  ... | _ , h | _ , d = _ , Substitute.table h d

  raised : ∀ {t} → Encoded t → Encoded (ren suc t)
  raised (_ , c) = _ , Rename.term {suc} refl c

  lookupCode : ∀ {Γ i A} → Valid Γ → Lookup Γ i A → Encoded A
  lookupCode (param✓ _ a) hereP = raised (encode a)
  lookupCode (local✓ _ a _) hereD = raised (encode a)
  lookupCode (param✓ g _) (skipP p) = raised (lookupCode g p)
  lookupCode (local✓ g _ _) (skipD p) = raised (lookupCode g p)

open Encoding In public
