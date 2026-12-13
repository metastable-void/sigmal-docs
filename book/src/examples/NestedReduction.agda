{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module NestedReduction where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawTerms true
open import RawConversion true using (U; Both; both; Select; pick)
open import RawTyping true using
  (Context; param; env; Lookup; hereP; hereD; skipP; skipD; Field; head; next; maxN)
open import NestedApplications using (reverse; call)
open import NestedTyping
open import NestedTransport
import NestedProjection as P

Formed : Context → Term → Set
Formed Γ A = Σ Nat (λ i → Γ ⊢ A ∶ U i)

lookup : ∀ {Γ i A} → Valid Γ → Lookup Γ i A → Formed Γ A
lookup (param✓ g a) hereP = _ , renameTyped weakerP a
lookup (local✓ g a _) hereD = _ , renameTyped weakerD a
lookup (param✓ g a) (skipP p) with lookup g p
... | _ , b = _ , renameTyped weakerP b
lookup (local✓ g a _) (skipD p) with lookup g p
... | _ , b = _ , renameTyped weakerD b

parts : ∀ {Γ A B T} → Γ ⊢ Pi A B ∶ T → Both (Formed Γ A) (Formed (param Γ A) B)
parts (product a b) = both (_ , a) (_ , b)
parts (convert p _ _) = parts p

-- Only earlier projections are substituted. Each is already typed at
-- the current field, even if the receiver needed a change of order.
fieldType : ∀ {Γ ks R i r k A} → Valid Γ → Row on Γ ks R i →
            (∀ {j B} → Field on r j R B → Γ ⊢ Get on j r ∶ B) → Field on r k R A → Formed Γ A
fieldType g (column _ a _) use head = _ , a
fieldType g (column _ a d) use (next p) =
  fieldType g (subRow (argument g (use head)) d) (λ f → use (next f)) p

validType : ∀ {Γ t A} → Valid Γ → Γ ⊢ t ∶ A → Formed Γ A
validType g (variable′ p) = lookup g p
validType g (universe′ i) = _ , universe′ (suc i)
validType g (product {i = i} {j} _ _) = _ , universe′ (maxN i j)
validType g (lambda a b _) = _ , product a b
validType g (apply′ f x) with validType g f
... | _ , t with parts t
...   | both _ (_ , b) = _ , substitute (argument g x) b
validType g (let′ a x t) with validType (local✓ g a x) t
... | _ , b = _ , substitute (initializer g x) b
validType g (convert _ b _) = _ , b
validType g (table′ {i = i} _) = _ , universe′ i
validType g (literal′ _ t _ _ _) = _ , t
validType g (get′ {on} h r p) = fieldType g h (get′ h r) p

data Body (Γ : Context) (A B t : Term) : Set where
  checked : ∀ {i j} → Γ ⊢ A ∶ U i → param Γ A ⊢ B ∶ U j → param Γ A ⊢ t ∶ B → Body Γ A B t

body : ∀ {Γ A B t T} → Γ ⊢ Lam A B t ∶ T → Body Γ A B t
body (lambda a b t) = checked a b t
body (convert f _ _) = body f

beta : ∀ {Γ A B t x T} → Valid Γ → Γ ⊢ App (Lam A B t) x ∶ T → Γ ⊢ t [ x ] ∶ T
beta g (convert u a p) = convert (beta g u) a p
beta {Γ} {A} {B} {x = x} g (apply′ {C} {D} f a) with body f | validType g f
... | checked u v t | _ , w with parts w
   | call {env Γ} {A} {B} {C} {D} {x} {x} (unique g (lambda u v t) f) (self g a)
...   | both _ (_ , d) | both h p = convert
  (substitute (argument g (convert a u (reverse h))) t) (substitute (argument g a) d) p

zeta : ∀ {Γ A v t T} → Valid Γ → Γ ⊢ Let A v t ∶ T → Γ ⊢ t [ v ] ∶ T
zeta g (convert u a p) = convert (zeta g u) a p
zeta g (let′ _ x t) = substitute (initializer g x) t

projection : ∀ {Γ js T xs k A} → Valid Γ → Γ ⊢ Get on k (Rec on js T xs) ∶ A →
             (p : Select k js) → Γ ⊢ pick p xs ∶ A
projection g t p with validType g t
... | _ , a = P.preserves g t a p

module Test where
  open import RawConversion true using (first; skip; miss; none)
  open import RawTyping true using (nil)
  open import NestedConversion using (module Compare)
  open import CompareDeclarations using (module Cases)
  open Cases using (original; swapped)
  open import NestedExamples using (Δ; method; direct)
  open NestedTyping.Example renaming (direct to applied)

  contracted : Γ ⊢ Get on 2 (var 0) ∶ (method [ var 0 ])
  contracted = beta valid applied

  defined : Γ ⊢ Let original (var 0) (var 0) ∶ original
  defined = let′ (table′ R) arg (variable′ hereD)

  unfolded : Γ ⊢ var 0 ∶ original
  unfolded = zeta valid defined

  -- The literal was checked in order X, Y, map. Its projection uses
  -- the declaration with Y first. The map depends on both type fields.
  context : Valid Δ
  context = param✓ (param✓ (param✓ nil✓ (universe′ 0)) (universe′ 0))
                   (product (variable′ (skipP hereP)) (variable′ (skipP hereP)))

  firstKey : Select 0 (0 ∷ 1 ∷ 2 ∷ [])
  firstKey = first refl (miss (λ ()) (miss (λ ()) none))
  secondKey : Select 1 (0 ∷ 1 ∷ 2 ∷ [])
  secondKey = skip (λ ()) (first refl (miss (λ ()) none))
  mapKey : Select 2 (0 ∷ 1 ∷ 2 ∷ [])
  mapKey = skip (λ ()) (skip (λ ()) (first refl none))

  entered : Δ ⊢ direct ∶ original
  entered = literal′ R (table′ R) (self context (table′ R)) (λ n → n)
    (value firstKey (variable′ (skipP (skipP hereP)))
    (value secondKey (variable′ (skipP hereP))
    (value mapKey (variable′ hereP) complete)))

  changed : Δ ⊢ direct ∶ swapped
  changed = convert entered (table′ S) (evidence (Compare.check context (table′ R) (table′ S) 0))

  projected : Δ ⊢ Get on 2 direct ∶ (method [ direct ])
  projected = get′ S changed (next (next head))

  chosen : Δ ⊢ var 0 ∶ (method [ direct ])
  chosen = projection context projected mapKey
