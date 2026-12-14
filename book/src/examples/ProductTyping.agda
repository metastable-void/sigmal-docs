{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ProductTyping where

open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import FunctionTerms using (_≡_; refl; sym; _∙_)
open import NaturalNormalForms using (Context; nat; there)
open import NaturalEvaluation using (Term; var)
open import NaturalConversion using (Map; terms; walk; lift; cons)
import NaturalConversion as C
open import JointNaturalLevels using (More; module Products)
open Products using (shift)
open import RecursiveLevels using (finite; omega; supNat)
open import FunctionChecking using (Decide; yes; no)
open import JointLevelComparison using (mapDecision)
open import OpenNaturalConversion using (compareOpen)
open import ProductFormation
open import ProductClosure using (Bound; single; joint; outer; normal; weaken)

private variable
  Γ Δ : Context

-- A signature lists opaque values. Only natural arguments can occur
-- in the indices of their types.
Signature : Context → Set
Signature Γ = List (Ty Γ)

data At {Γ : Context} : Signature Γ → Nat → Ty Γ → Set where
  first : ∀ {xs A} → At (A ∷ xs) 0 A
  later : ∀ {xs i A B} → At xs i A → At (B ∷ xs) (suc i) A

assign : Map Term Γ Δ → Signature Γ → Signature Δ
assign σ [] = []
assign σ (A ∷ xs) = sub σ A ∷ assign σ xs

lookup : (σ : Map Term Γ Δ) → ∀ {xs i A} → At xs i A → At (assign σ xs) i (sub σ A)
lookup σ first = first
lookup σ (later p) = later (lookup σ p)

raised : (σ : Map Term Γ Δ) (xs : Signature Γ) →
         assign (lift terms σ) (assign shift xs) ≡ assign shift (assign σ xs)
raised σ [] = refl
raised σ (A ∷ xs)
  rewrite fusion {σ = lift {A = nat} terms σ} {shift} {υ = λ x → C.walk C.names there (σ x)}
            (λ _ → refl) A
        | fusion {σ = shift} {σ} {υ = λ x → C.walk C.names there (σ x)}
            (λ x → weaken (σ x)) A
        | raised σ xs = refl

drop : (a : Term Γ nat) (xs : Signature Γ) → assign (cons a var) (assign shift xs) ≡ xs
drop a [] = refl
drop a (A ∷ xs) rewrite fusion {σ = cons a var} {shift} {var} (λ _ → refl) A
                       | identity {σ = var} (λ _ → refl) A | drop a xs = refl

data Expr (Γ : Context) : Set where
  ref : Nat → Expr Γ
  type : Ty Γ → Expr Γ
  lam : Expr (More Γ) → Expr Γ
  app : Expr Γ → Term Γ nat → Expr Γ

send : Map Term Γ Δ → Expr Γ → Expr Δ
send σ (ref i) = ref i
send σ (type A) = type (sub σ A)
send σ (lam t) = lam (send (lift terms σ) t)
send σ (app f a) = app (send σ f) (walk terms σ a)

infix 3 _⊢_∶_
data _⊢_∶_ {Γ : Context} (xs : Signature Γ) : Expr Γ → Ty Γ → Set where
  given : ∀ {i A l} → At xs i A → Forms A l → xs ⊢ ref i ∶ A
  small : ∀ {A k} → Forms A (single (finite k)) → xs ⊢ type A ∶ U k
  intro : ∀ {t B l} → Forms (Π B) l → assign shift xs ⊢ t ∶ B → xs ⊢ lam t ∶ Π B
  call : ∀ {f B} → xs ⊢ f ∶ Π B → ∀ a → xs ⊢ app f a ∶ B [ a ]
  cast : ∀ {t A B} → xs ⊢ t ∶ A → A ≃ B → xs ⊢ t ∶ B

formed : ∀ {xs : Signature Γ} {t A} → xs ⊢ t ∶ A → Σ (Bound Γ) (Forms A)
formed (given _ p) = _ , p
formed (small {k = k} _) = _ , universe k
formed (intro p _) = _ , p
formed (call p a) with formed p
... | _ , over q = _ , specialize (cons a var) q
formed (cast p eq) with formed p
... | _ , q = _ , convert eq q

substitute : (σ : Map Term Γ Δ) → ∀ {xs t A} → xs ⊢ t ∶ A →
             assign σ xs ⊢ send σ t ∶ sub σ A
substitute σ (given p q) = given (lookup σ p) (specialize σ q)
substitute σ (small {k = k} p) = cast (small (specialize σ p)) (index (normal (walk terms σ k)))
substitute σ {xs} (intro p q) with substitute (lift terms σ) q
... | b rewrite raised σ xs = intro (specialize σ p) b
substitute σ (call {B = B} f a) rewrite instantiate σ B a = call (substitute σ f) (walk terms σ a)
substitute σ (cast p eq) = cast (substitute σ p) (move σ eq)

argument : ∀ {xs : Signature Γ} {f a b A} → xs ⊢ app f a ∶ A → a C.≈ b → xs ⊢ app f b ∶ A
argument (call {B = B} h _) p = cast (call h _) (sameArgument (C.flip p) B)
argument (cast h eq) p = cast (argument h p) eq

body : ∀ {xs : Signature Γ} {b B} → xs ⊢ lam b ∶ Π B → assign shift xs ⊢ b ∶ B
body (intro _ p) = p
body (cast p (product e)) = cast (body p) e

beta : ∀ {xs : Signature Γ} {b a A} → xs ⊢ app (lam b) a ∶ A →
       xs ⊢ send (cons a var) b ∶ A
beta {xs = xs} (call p a) with substitute (cons a var) (body p)
... | q rewrite drop a xs = q
beta (cast p e) = cast (beta p) e

oneSlot : ∀ {xs : Signature Γ} {i A B} → At xs i A → At xs i B → A ≡ B
oneSlot first first = refl
oneSlot (later p) (later q) = oneSlot p q

unique : ∀ {xs : Signature Γ} {t A B} → xs ⊢ t ∶ A → xs ⊢ t ∶ B → A ≃ B
unique (cast p eq) q = trans (reverse eq) (unique p q)
unique p (cast q eq) = trans (unique p q) eq
unique (given p _) (given q _) rewrite oneSlot p q = self _
unique (small p) (small q) with exact p q
... | refl = self _
unique (intro _ p) (intro _ q) = product (unique p q)
unique (call p a) (call q .a) with unique p q
... | product eq = move (cons a var) eq

-- Supply a checked term for every opaque reference, including unused
-- ones. A natural binder shifts the images but adds no reference slot.
Supplies : Signature Γ → Signature Γ → (Nat → Expr Γ) → Set
Supplies xs ys ρ = ∀ {i A} → At xs i A → ys ⊢ ρ i ∶ A

under : ∀ (xs : Signature Γ) {ys ρ} → Supplies xs ys ρ →
        Supplies (assign shift xs) (assign shift ys) (λ i → send shift (ρ i))
under [] h ()
under (_ ∷ xs) h first = substitute shift (h first)
under (_ ∷ xs) h (later p) = under xs (λ q → h (later q)) p

replace : (Nat → Expr Γ) → Expr Γ → Expr Γ
replace ρ (ref i) = ρ i
replace ρ (type A) = type A
replace ρ (lam t) = lam (replace (λ i → send shift (ρ i)) t)
replace ρ (app f a) = app (replace ρ f) a

link : ∀ {xs ys : Signature Γ} {ρ t A} → Supplies xs ys ρ → xs ⊢ t ∶ A → ys ⊢ replace ρ t ∶ A
link h (given p _) = h p
link h (small p) = small p
link {xs = xs} h (intro p q) = intro p (link (under xs h) q)
link h (call p a) = call (link h p) a
link h (cast p eq) = cast (link h p) eq

-- Once we know a term's universe, uniqueness makes comparison of the
-- two indices both necessary and sufficient for a new request.
atUniverse : ∀ {xs : Signature Γ} {t k} → xs ⊢ t ∶ U k → (m : Term Γ nat) →
             Decide (xs ⊢ t ∶ U m)
atUniverse {k = k} p m = mapDecision (λ eq → cast p (index eq))
  (λ q → extract (unique p q)) (compareOpen k m)
  where
  extract : ∀ {k m : Term _ nat} → U k ≃ U m → k C.≈ m
  extract (index eq) = eq

private
  Finite : Bound Γ → Set
  Finite {Γ} l = Σ (Term Γ nat) (λ k → l ≡ single (finite k))

  finite? : (l : Bound Γ) → Decide (Finite l)
  finite? (single (finite m)) = yes (m , refl)
  finite? (single omega) = no (λ { (_ , ()) })
  finite? (single (supNat _)) = no (λ { (_ , ()) })
  finite? (joint _) = no (λ { (_ , ()) })
  finite? (outer _) = no (λ { (_ , ()) })

  required : ∀ {xs : Signature Γ} {A B l} → Forms A l → xs ⊢ type A ∶ B → Finite l
  required p (small q) = _ , exact p q
  required p (cast q _) = required p q

valueAt : (xs : Signature Γ) (A : Ty Γ) (k : Term Γ nat) → Decide (xs ⊢ type A ∶ U k)
valueAt xs A k with infer A
... | l , p with finite? l
...   | yes (_ , refl) = atUniverse (small p) k
...   | no n = no (λ q → n (required p q))
