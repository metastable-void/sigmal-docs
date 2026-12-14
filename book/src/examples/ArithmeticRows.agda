{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ArithmeticRows where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawTerms true
open import RawConversion true as C using (Both; both; Select; pick; first; skip)
open import RawTyping true using (Context; param; env; Field)
import RawDefinitions true as D
import FunctionTerms as F
import ArithmeticConversion as A
import ArithmeticFunctions as L
import ArithmeticContexts as H
import ArithmeticUniqueness as Types
import ArithmeticProducts as P
open import ArithmeticScope using (Prefix; module With)
open import ArithmeticSubstitution using (module Under)
import ArithmeticBinders as Bind

module Using (Law : F.Term → F.Term → Set) (match : P.Fits Law) where
  open Types.Using Law match using (module Inspect; module Products)
  open With Law using (Compare; module J; ordinary)
  open Under Law using (Known; argument; subRow)
  module Binder = Bind.Using Law match
  open Binder using (Replacement; module Replacement; module In)
  open Replacement
  open H.Closure (P.Rule Law) using (Rows; node′; more; empty)

  -- A row tail must remain a row. A convertible expression alone could
  -- hide the tail behind a redex, where J.column cannot inspect it.
  data Edits (Γ : Context) : Term → Term → Set where
    fixed : ∀ {B} → Edits Γ B B
    revise : ∀ {e k A A′ B B′} → Replacement Γ A A′ → Edits (param Γ A) B B′ →
      Edits Γ (RCons e k A B) (RCons e k A′ B′)

  rowEq : ∀ n {Γ R S} → Prefix n Γ → Edits Γ R S → Compare (env Γ) R S
  rowEq n p fixed = ordinary (D.raw C.equal)
  rowEq n {Γ} p (revise {A = A} x rest) = Products.At.restore n Γ p (node′
    (more (Products.At.forward n Γ p (equation x))
      (more (Products.At.forward (suc n) (param Γ A) p (rowEq (suc n) p rest)) empty)))

  reviseRow : ∀ n {Γ e ks R S i} → Prefix n Γ → Known Γ → Edits Γ R S →
    J.Row e Γ ks R i → J.Row e Γ ks S i
  reviseRow n p g fixed h = h
  reviseRow n {Γ} p g (revise x rest) (J.column k a b) =
    J.column k (preserves x a) (Binder.retypeRow (In.paramChange n Γ p g a (equation x))
      (reviseRow (suc n) p (Under.extendP Law {n} p g a) rest b))

  checkType : ∀ n {Γ R S T} → Prefix n Γ → Known Γ → Edits Γ R S → Γ J.⊢ R ∶ T → Γ J.⊢ S ∶ T
  checkType n p g fixed t = t
  checkType n p g d@(revise _ _) (J.table′ h) = J.table′ (reviseRow n p g d h)
  checkType n p g d@(revise _ _) (J.convert t b q) = J.convert (checkType n p g d t) b q

  module At (n : Nat) (Γ : Context) (p : Prefix n Γ) (g : Known Γ) where
    open Inspect n Γ p
    module Here = In.Here n Γ p g
    open J using (_⊢_∶_; Row; Entries; emptyRow; column; complete; value; convert; get′; literal′)
    open Walk using (retarget; follow)

    declaration : ∀ {R S} → Edits Γ R S → Replacement Γ R S
    equation (declaration d) = rowEq n p d
    preserves (declaration d) = checkType n p g d

    projectEntry : ∀ {e h k js T xs} (a : Select k js) →
      Replacement Γ (Get h k (Rec e js T xs)) (pick a xs)
    equation (projectEntry a) = Walk.projection a
    preserves (projectEntry a) t = Walk.preserves t a

    checkGet : ∀ {e k r s} → Replacement Γ r s → Here.Preserves (Get e k r) (Get e k s)
    checkGet {e} {k} {r} {s} d t@(get′ {R = R} {A = A} h x f) =
      use (follow f h (get′ h (preserves d x)) (ordinary (D.raw C.equal)) (equation d))
      where
        use : Σ Term (λ B → Both (Field e s k R B) (Compare (env Γ) A B)) → Γ ⊢ Get e k s ∶ A
        use (_ , both f′ c) = convert (get′ h (preserves d x) f′) (J.Formed.formation (Here.result t)) (reverse c)
    checkGet d (convert t b c) = convert (checkGet d t) b c

    receiver : ∀ {e k r s} → Replacement Γ r s → Replacement Γ (Get e k r) (Get e k s)
    equation (receiver {e} {k} d) = fill (Get e k (var 0)) (equation d)
    preserves (receiver d) = checkGet d

    -- Match each replacement to the literal entry selected by the declaration.
    data Changes : (js : List Nat) → Fields (slots js) → Fields (slots js) → Set where
      finish : Changes [] end end
      add : ∀ {j js x y xs ys} → Replacement Γ x y → Changes js xs ys →
        Changes (j ∷ js) (x ▹ xs) (y ▹ ys)

    atKey : ∀ {k js xs ys} (p : Select k js) → Changes js xs ys → Replacement Γ (pick p xs) (pick p ys)
    atKey (first _ _) (add x _) = x
    atKey (skip _ p) (add _ xs) = atKey p xs

    via : ∀ {js xs ys} → Changes js xs ys → Rows n (subFields Base.σ xs) (subFields Base.σ ys)
    via finish = empty
    via (add x xs) = more (Base.forward (equation x)) (via xs)

    entries : ∀ {e h js xs ys ks R i} → Row h Γ ks R i → Entries e Γ js xs R →
      Changes js xs ys → Entries e Γ js ys R
    entries emptyRow complete d = complete
    entries (column _ _ b) (value {B = B} k x rest) d =
      value k y (retarget (entries (subRow (argument n p x) b) rest d)
        (subRow (argument n p y) b) (fill B (equation step)))
      where
        step = atKey k d
        y = preserves step x

    checkRec : ∀ {e js T T′ xs ys} → Replacement Γ T T′ → Changes js xs ys →
      Here.Preserves (Rec e js T xs) (Rec e js T′ ys)
    checkRec a d (literal′ h t q c xs) =
      convert (literal′ h (preserves a t) (trans back′ q) c (entries h xs d)) t back′
      where back′ = reverse (equation a)
    checkRec a d (convert t b q) = convert (checkRec a d t) b q

    recordStep : ∀ {e js T T′ xs ys} → Replacement Γ T T′ → Changes js xs ys →
      Replacement Γ (Rec e js T xs) (Rec e js T′ ys)
    equation (recordStep a d) = Base.restore (node′ (more (Base.forward (equation a)) (via d)))
    preserves (recordStep a d) = checkRec a d

open Using A.Equation P.roots public
module Extended = Using L.Law P.Functions.pairs
