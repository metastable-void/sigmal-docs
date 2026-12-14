{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ArithmeticSeparation where

open import Agda.Builtin.Bool using (true; false)
open import FunctionTerms
open import FunctionConversion using (_≈_; Empty; applied; variableHead)
open import TargetEmbedding using (embed; replace)
open import ResolvedKeyConversion using (up)
open import ArithmeticConversion
open import ArithmeticModel renaming (negative to negCase)
import RawTerms true as R
import RawConversion true as C
import RawExchange true as X
import RawDefinitions true as D
import RawTyping true as T
import FunctionEmbedding as Emb
import RationalWitness as W
import FunctionTyping as Ty
open import LocalDefinitions using (expand)

-- Interpret the two eliminators and four constructors. Eq and Bool stay rigid.
slot : Sub
slot 5 = elim
slot 6 = negCase
slot 7 = positive
slot 9 = elim
slot 10 = next
slot 11 = base
slot i = var i

-- Expand the prelude's local definitions before interpreting arithmetic.
assign : Sub
assign i = sub slot (expand (Ty.env At.Δ) i)

θ : R.Sub
θ i = embed (assign i)

model : Term → Term
model t = sub assign (up 4 t)

root : ∀ {x y} → Equation x y → model x ≈ model y
root (atZero _) = zeroRule _ _ _ _
root (atNext _) = nextRule _ _ _ _ _
root (atPos _) = posRule _ _ _ _ _
root (atNeg _) = negRule _ _ _ _ _

_~_ : R.Term → R.Term → Set
t ~ u = X.Converts (R.sub θ t) (R.sub θ u)

images : R.Sub
images i = embed (slot i)

fuse : ∀ t → R.sub images (R.sub (D.expand site) t) ≡ R.sub θ t
fuse t = R.subSub images (D.expand site) θ law t
  where
    law : ∀ i → R.sub images (D.expand site i) ≡ θ i
    law i = cong (R.sub images) (sym (Emb.entry At.Δ i))
      ∙ sym (replace slot images (λ _ → refl) (expand (Ty.env At.Δ) i))

plain : ∀ {e t u} → e ≡ site → D.In e t u → t ~ u
plain {t = t} {u} refl q = X.follows (X.reduces (D.equality (sym (fuse t))))
  (X.follows (D.substAll images (D.fullExpansion q)) (X.reduces (D.equality (fuse u))))

simulate : ∀ {t u} → model t ≈ model u → here t ~ here u
simulate {t} {u} e = X.reduces (C.chain (D.equality (sym (replace assign θ (λ _ → refl) (up 4 t))))
  (C.chain (Emb.convertible e) (D.equality (replace assign θ (λ _ → refl) (up 4 u)))))

appCong : ∀ {f g a b} → X.Converts f g → X.Converts a b → X.Converts (R.App f a) (R.App g b)
appCong {f} {g} {a} {b} p q = D.atVariables (R.consSub f (R.consSub a R.var))
  (R.consSub g (R.consSub b R.var)) (λ { zero → p ; (suc zero) → q ; (suc (suc _)) → X.reduces C.equal })
  (R.App (R.var 0) (R.var 1))

interpret : ∀ {e x y} → e ≡ site → Compare e x y → x ~ y
interpret p (ordinary r) = plain p r
interpret p (generated {x} {y} r) = simulate {x} {y} (root r)
interpret p (app f a) = appCong (interpret p f) (interpret p a)
interpret p (reverse t) = X.backwards (interpret p t)
interpret p (trans t u) = X.follows (interpret p t) (interpret p u)

-- Only head variables and their successive applications need inversion.
first : ∀ {A B : Set} → C.Both A B → A
first (C.both x _) = x

result : ∀ a {A B C D} → R.Pi A B ~ R.Pi C D → R._[_] B a ~ R._[_] D a
result a {B = B} {D = D} e with X.products e
... | C.both _ codomain = X.follows (X.reduces (D.equality (R.subSingle θ B a)))
  (X.follows (D.substAll (R.single (R.sub θ a)) codomain)
    (X.reduces (D.equality (sym (R.subSingle θ D a)))))

open W.Standard using (final; ctor; sound; answer; required; firstThree; yes; evaluate; Proves; accepts)
open import FunctionNormalization using (absurd)
open import NeutralConversion using (decompose; argument)
open import RationalLiteral using (Signed; Canonical; negative; nonnegative; valid-sound)
open import ArithmeticSteps using (flag)
open import RationalWitness using (rat)

separate : final true ~ final false → Empty
separate p = different (Emb.reflect (sub assign (At.W (flag true))) (sub assign (At.W (flag false)))
  (X.follows (X.reduces (D.equality (replace assign θ (λ _ → refl) (At.W (flag true)))))
    (X.follows p (X.reduces (D.equality (sym (replace assign θ (λ _ → refl) (At.W (flag false)))))))))
  where
    clash : ∀ {x y} → App (var 15) x ≈ App (var 16) y → Empty
    clash e with decompose (applied (variableHead 15)) (applied (variableHead 16)) e
    ... | argument () _
    different : ∀ {a b c d x y} →
      App (App (App (var 3) a) (App (var 15) x)) b ≈ App (App (App (var 3) c) (App (var 16) y)) d → Empty
    different e with decompose (applied (applied (applied (variableHead 3))))
                               (applied (applied (applied (variableHead 3)))) e
    ... | argument (argument _ impossible) _ = clash impossible

literal : Signed → Nat → R.Term
literal p q = R.App (embed (ctor p q)) (embed At.w)

-- A different comparison can use this rejection proof if each equality
-- it admits in this prefix holds in the same interpretation.
module Reject {Rel : D.Env → R.Term → R.Term → Set}
              (respects : ∀ {x y} → Rel site x y → x ~ y) where
  module K = T.Judgments Rel

  unique : ∀ {t A B} → C.Neutral t → Δ T.⊢ t ∶ A → Δ K.⊢ t ∶ B → A ~ B
  unique n (T.convert p _ e) q = X.follows (X.backwards (interpret refl (ordinary e))) (unique n p q)
  unique n p (K.convert q _ e) = X.follows (unique n p q) (respects e)
  unique () (T.table′ T.emptyRow) _
  unique () (T.table′ (T.column _ _ _)) _
  unique (C.variableHead i) (T.variable′ p) (K.variable′ q) =
    X.reduces (D.equality (cong (R.sub θ) (T.lookupUnique p q)))
  unique (C.applied {a = a} h) (T.apply′ {A} {B} f _) (K.apply′ {C} {D} g _) =
    result a {A} {B} {C} {D} (unique h f g)

  domain : ∀ {f x A B C E} → C.Neutral f → C.Neutral x →
    Δ T.⊢ f ∶ R.Pi A B → Δ T.⊢ x ∶ C → Δ K.⊢ R.App f x ∶ E → C ~ A
  domain nf nx f x (K.convert t _ _) = domain nf nx f x t
  domain nf nx f x (K.apply′ g y) =
    X.follows (unique nx x y) (X.backwards (first (X.products (unique nf f g))))

  necessary : ∀ p q {A} → Δ K.⊢ literal p q ∶ A → Canonical p q
  necessary p q t = sound p q (supply (answer p q) complete)
    where
      compared : final true ~ required p q
      compared = domain (C.applied (C.applied (C.applied (C.variableHead 0))))
        (C.applied (C.applied (C.variableHead 2))) (firstThree p q) yes t
      complete : final true ~ final (answer p q)
      complete = X.follows compared (X.backwards (interpret refl (under (evaluate p q))))
      supply : ∀ b → final true ~ final b → Proves b
      supply true _ = yes
      supply false e = absurd (separate e)

open Reject {Compare} (interpret refl) public using (necessary)

minusHalf : Δ J.⊢ literal (negative 0) 2 ∶ embed rat
minusHalf = build (negative 0) 2 (valid-sound _ _ refl)

unreduced : ∀ {A} → Δ J.⊢ literal (nonnegative 2) 4 ∶ A → Empty
unreduced t = W.unreduced (accepts (nonnegative 2) 4 (necessary (nonnegative 2) 4 t))

zeroDenominator : ∀ p {A} → Δ J.⊢ literal p 0 ∶ A → Empty
zeroDenominator p t = W.zeroDenominator p (accepts p 0 (necessary p 0 t))
