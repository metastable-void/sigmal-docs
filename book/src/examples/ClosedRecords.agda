{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ClosedRecords where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawTerms true
open import Agda.Builtin.Maybe using (just)
open import RawTyping true using (Context; env; Lookup) renaming (nil to closed)
open import RawConversion true using (U; Steps; One; Empty; stop; inside; here; contractApp; contractLet; contractGet)
open import RecordConversion using (Normal)
open import RecordHeads using (Kind; sort; arrow; recordType; tag; fixed; StableHead)
open import NestedApplications using (In; compose; reverse)
open import NestedProjection using (selected; found)
open import NestedTyping
open import NestedHeads using (forced)
open import NestedPreservation using (many)

-- Allow an abstract type variable, but no variable that could hide a
-- function or record. The empty context satisfies this immediately.
TypeVariables : Context → Set
TypeVariables Γ = ∀ {i A} → Lookup Γ i A → Σ Nat (λ j → In (env Γ) A (U j))

data Canonical (Γ : Context) : Kind → Term → Set where
  abstractType : ∀ {i A} → Lookup Γ i A → Canonical Γ sort (var i)
  sortValue : ∀ {i} → Canonical Γ sort (U i)
  functionType : ∀ {A B} → Canonical Γ sort (Pi A B)
  row : ∀ {ks R i} → Row on Γ ks R i → Canonical Γ sort R
  function : ∀ {A B t} → Canonical Γ arrow (Lam A B t)
  recordValue : ∀ {ks R xs} → Canonical Γ recordType (Rec on ks R xs)

data Result (Γ : Context) (t A : Term) : Set where
  canonical : ∀ {f xs k} → tag f ≡ just k → In (env Γ) A (node f xs) → Canonical Γ k t →
              Result Γ t A

stable : ∀ {f xs k} → tag f ≡ just k → StableHead (node f xs)
stable eq p = fixed eq p ∙ sym eq

atHead : ∀ {Γ t f xs k} → tag f ≡ just k → Result Γ t (node f xs) → Canonical Γ k t
atHead {f = f} eq (canonical h p v) with sym eq ∙ forced stop (stable {f} eq) h p
... | refl = v

atRow : ∀ {Γ t R ks i} → Row on Γ ks R i → Result Γ t R → Canonical Γ recordType t
atRow emptyRow = atHead refl
atRow (column _ _ _) = atHead refl

absurd : ∀ {P : Set} → Empty → P
absurd ()

classify : ∀ {Γ t T} → Valid Γ → TypeVariables Γ → Γ ⊢ t ∶ T → Normal One t → Result Γ t T
classify g ctx (convert t _ e) n with classify g ctx t n
... | canonical h p v = canonical h (compose (reverse e) p) v
classify g ctx (variable′ p) n with ctx p
... | _ , eq = canonical refl eq (abstractType p)
classify g ctx (universe′ _) n = canonical refl sortSelf sortValue
classify g ctx (product _ _) n = canonical refl sortSelf functionType
classify g ctx (table′ {on} h) n = canonical refl sortSelf (row h)
classify g ctx (lambda {A} {B} a b _) n =
  canonical {xs = A ▹ B ▹ end} refl (self g (product a b)) function
classify g ctx (literal′ {on} emptyRow _ eq _ _) n = canonical refl eq recordValue
classify g ctx (literal′ {on} (column {A = A} {B = B} _ _ _) _ eq _ _) n =
  canonical {xs = A ▹ B ▹ end} refl eq recordValue
classify g ctx (let′ _ _ _) n = absurd (n contractLet)
classify g ctx (apply′ f x) n with atHead refl (classify g ctx f (λ p → n (inside (here p))))
... | function = absurd (n contractApp)
classify g ctx p@(get′ {on} h r _) n with atRow h (classify g ctx r (λ q → n (inside (here q))))
... | recordValue with selected g p
...   | found key _ _ = absurd (n (contractGet key))

closedForm : ∀ {t T} → closed ⊢ t ∶ T → Normal One t → Result closed t T
closedForm = classify nil✓ (λ ())

normalResult : ∀ {t u T} → closed ⊢ t ∶ T → Steps t u → Normal One u → Result closed u T
normalResult p steps = closedForm (many nil✓ p steps)
