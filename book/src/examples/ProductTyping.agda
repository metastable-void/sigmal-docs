{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ProductTyping where

open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; suc)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import FunctionTerms using (_≡_; refl; sym; _∙_)
open import NaturalNormalForms using (Context; nat; there; empty)
open import NaturalEvaluation using (Term; var; s)
open import NaturalConversion using (Map; terms; walk; lift; cons; answer; numeral; convertsToAnswer)
import NaturalConversion as C
open import JointNaturalLevels using (More; module Products)
open Products using (shift)
open import RecursiveLevels using (finite; omega; supNat)
open import FunctionChecking using (Decide; yes; no)
open import JointLevelComparison using (mapDecision)
open import OpenNaturalConversion using (compareOpen; nf; nfEq; renameEq)
open import ProductFormation
open import ProductClosure using (Bound; single; normal; weaken; replay; module Meaning)
open import FunctionConversion using (Both; both)
import LevelModel as L
import ProductClosure as Close
import NaturalStorage as S
open import UniformFieldLevels using (fromMax)
import RecursiveLevels as R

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

-- Finite storage uses an upper bound. A type supplied as a value
-- must additionally convert to the requested universe.
data Stores {Γ} (A : Ty Γ) (e : Term Γ nat) : Set where
  fits : ∀ {k} → Forms A (single (finite k)) → S.Bound k e → Stores A e

private
  bodyForm : ∀ {A : Ty (More Γ)} {l k} → Forms (Π A) l → l ≡ single (finite k) →
             Forms A (single (finite (nf (R.raise k))))
  bodyForm (over {l = l} p) eq with Close.finiteBody l (fixed p) eq
  ... | refl = p

  place : (σ : Map Term Γ Δ) (k e : Term Γ nat) → S.Bound k e →
          S.Bound (nf (walk terms σ k)) (walk terms σ e)
  place σ k e q rewrite nfEq (normal (walk terms σ k)) = S.Import.replay σ k e q

  down : ∀ {A : Ty (More Γ)} {e} → Stores (Π A) e → Stores A (R.raise e)
  down {e = e} (fits {k} p q) = fits (bodyForm p refl) underBinder
    where
    underBinder : S.Bound (nf (R.raise k)) (R.raise e)
    underBinder rewrite sym (weaken k) | sym (weaken e) = place shift k e q

  up : ∀ {A : Ty (More Γ)} {e} → Stores A (R.raise e) → Stores (Π A) e
  up {e = e} (fits {k} p q) with R.level k | over p | S.Products.close k e q
  ... | finite _ | form | ok = fits form ok
  ... | omega | _ | ()
  ... | supNat _ | _ | ()

store : (A : Ty Γ) (e : Term Γ nat) → Decide (Stores A e)
store (U k) e = mapDecision accept extract (S.check (s k) e)
  where
  accept : S.Bound (s k) e → Stores (U k) e
  accept q = fits (universe k) canonical
    where
    canonical : S.Bound (nf (s k)) e
    canonical rewrite nfEq (normal (s k)) = q

  extract : Stores (U k) e → S.Bound (s k) e
  extract (fits p q) with exact p (universe k)
  ... | refl rewrite nfEq (normal (s k)) = q
store (Π A) e = mapDecision up down (store A (R.raise e))

storeAfter : (σ : Map Term Γ Δ) → ∀ {A e} → Stores A e → Stores (sub σ A) (walk terms σ e)
storeAfter σ {e = e} (fits {k} p q) = fits (specialize σ p) (place σ k e q)

-- The bound covers every tuple of natural arguments after the import.
allResults : (σ : Map Term Γ empty) → ∀ {A e} → Stores A e →
             Semantics.Entries (L.fin (answer (walk terms σ e))) σ A
allResults σ {e = e} (fits {k} p q) with Semantics.allEntries (L.fin (answer (walk terms σ e))) σ p
... | both each _ = each (Meaning.pair covered)
  where
  covered : L.fin (answer (walk terms var (nf (walk terms σ k)))) L.⊑ L.fin (answer (walk terms σ e))
  covered rewrite C.identitySub {σ = var} (λ _ → refl) (nf (walk terms σ k))
                | C.equalAnswers (normal (walk terms σ k)) =
    L.fin-fin (fromMax (S.sound {walk terms σ k} {walk terms σ e} (S.Import.replay σ k e q)))

-- An exact request can compare the indices directly under every binder.
valueAt : (xs : Signature Γ) (A : Ty Γ) (k : Term Γ nat) → Decide (xs ⊢ type A ∶ U k)
valueAt xs (U k) m = atUniverse (small (universe k)) m
valueAt xs (Π A) m = mapDecision (λ p → remove p C.same) enter
  (valueAt (assign shift xs) A (R.raise m))
  where
  remove : ∀ {k} → assign shift xs ⊢ type A ∶ U k → k C.≈ R.raise m → xs ⊢ type (Π A) ∶ U m
  remove (small p) eq with over p
  ... | q rewrite R.independent m eq = cast (small q) (index (normal m))
  remove (cast p (index e)) eq = remove p (C.chain e eq)

  enter : ∀ {k} → xs ⊢ type (Π A) ∶ U k → assign shift xs ⊢ type A ∶ U (R.raise k)
  enter (small p) = cast (small (bodyForm p refl)) (index (normal _))
  enter (cast p (index eq)) = cast (enter p) (index (renameEq there eq))

-- A nondependent consumer D → B has one additional parameter slot.
-- D and B form independently of the body and of the slot's contents.
module Consumer where
  Body : Ty Γ → Ty Γ → Expr Γ → Set
  Body D B t = (D ∷ []) ⊢ t ∶ B

  apply : ∀ {xs : Signature Γ} {D B t f} → Body D B t →
          xs ⊢ f ∶ D → xs ⊢ replace (λ _ → f) t ∶ B
  apply {xs = xs} {D} {f = f} p q = link installed p
    where
    installed : Supplies (D ∷ []) xs (λ _ → f)
    installed first = q

  level : Ty Γ → Bound Γ
  level A = fst (infer A)

  fresh : (σ : Map Term Γ Δ) (A : Ty Γ) → replay σ (level A) ≡ level (sub σ A)
  fresh σ A = exact (specialize σ (snd (infer A))) (snd (infer (sub σ A)))

  module Maximum (b : L.Lv) where
    open Meaning {empty} var b using (Covers; correct)

    -- A bound on a maximum must cover both operands.
    CoversArrow : Map Term Γ empty → Ty Γ → Ty Γ → Set
    CoversArrow σ D B = Both (Covers (replay σ (level D))) (Covers (replay σ (level B)))

    recompute : (σ : Map Term Γ empty) (D B : Ty Γ) →
                CoversArrow σ D B ≡ Both (Covers (level (sub σ D))) (Covers (level (sub σ B)))
    recompute σ D B rewrite fresh σ D | fresh σ B = refl

    private
      transport : ∀ {a c} → a ≡ c → Covers a → Covers c
      transport refl h = h

      -- The bound covers every numeral. Convert the closed argument
      -- to its numeral, then compare the two typings of the same call.
      result : ∀ {xs : Signature empty} {t a R B l k} →
               Forms (Π R) l → Forms B k →
               xs ⊢ t ∶ Π R → xs ⊢ app t a ∶ B → Covers l → Covers k
      result {a = a} (over {l = l} p) q f g h with correct l
      ... | both each _ = transport (exact (convert eq (specialize (cons n var) p)) q) (each h (answer a))
        where
        n = numeral {empty} (answer a)
        eq = unique (call f n) (argument g (convertsToAnswer a))

    -- The conclusion concerns upper bounds only.
    direct : (σ : Map Term Γ empty) → ∀ {R B a} → Body (Π R) B (app (ref 0) a) →
             Both (CoversArrow σ (Π R) B → Covers (replay σ (level (Π R))))
                  (Covers (replay σ (level (Π R))) → CoversArrow σ (Π R) B)
    direct σ {R} {B} p = both (λ { (both h _) → h }) (λ h → both h
      (result (specialize σ domain) (specialize σ (snd (infer B)))
              (substitute σ (given first domain)) (substitute σ p) h))
      where
      domain = snd (infer (Π R))
