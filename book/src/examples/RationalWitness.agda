{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RationalWitness where

open import Agda.Builtin.Bool using (true; false)
open import Agda.Builtin.Maybe using (just)
open import FunctionTerms
open import FunctionConversion using (U; Empty; Both; both; variableHead; applied)
open import FunctionTyping using (_⊢_∶_; param; apply′; variable′; hereP; skipP; renameTyped; weakenP)
open import FunctionBinders using (signature)
open import ClosedIdentityReplay using (module UnitReplay; atEndpoints; module Endpoints)
open import ResolvedKeyConversion using (up)
open import TargetEmbedding using (embed; shift)
open import PreludeExports using (before)
open import ArithmeticSteps using (Γ; flag; integer; num)
open import PreludeLink using (include)
import ScalarInstall as Base
import ScalarValidity as Flags
import EuclidEvaluation as E
import FunctionEmbedding as Emb
import RationalCheck as Q
import PreludeRationals as L

-- Eq, Refl, Rat, Make. The predicate sees the three further arguments of Make.
test : Term → Term
test f = App (App (up 6 f) (var 1)) (var 0)
make : Term → Term
make f = Pi (var 17) (Pi (up 4 Q.I) (Pi (up 5 Q.N)
  (Pi (atEndpoints (var 5) (up 6 Q.B) (test f) (up 6 Q.yes)) (App (var 4) (var 3)))))

scope = param (param (param Γ (signature UnitReplay.sameHeader))
  (signature UnitReplay.reflHeader)) (Pi (var 16) (U 0))

import RawTerms true as R
import RawTyping true as T
import PreludeDeclarations as P

raise : Nat → R.Term → R.Term
raise zero t = t
raise (suc n) t = R.ren suc (raise n t)

lifted : ∀ n t → embed (up n t) ≡ raise n (embed t)
lifted zero t = refl
lifted (suc n) t = shift (up n t) ∙ cong (R.ren suc) (lifted n t)

raw : R.Term → R.Term
raw f = R.Pi (R.var 17) (R.Pi (embed (up 4 Q.I)) (R.Pi (embed (up 5 Q.N))
  (R.Pi (R.App (R.App (R.App (R.var 5) (embed (up 6 Q.B)))
    (R.App (R.App f (R.var 1)) (R.var 0))) (embed (up 6 Q.yes))) (R.App (R.var 4) (R.var 3)))))

module Link (f : Term) (p : L.prefix ⊢ f ∶ up 1 P.testType) where
  module A = L.WithTest f p
  fn = ren suc f
  installed : before 29 A.Δ ≡ just (Emb.context (param scope (make fn)))
  installed = cong (λ h → just (T.param (Emb.context scope) (raw h)))
    (sym (lifted 6 fn ∙ cong (raise 6) (shift f)))

-- Move Make across its own binder, then supply the brand and the two numbers.
-- The validator starts outside all three argument binders.
open import LocalDefinitions using (expandShift; dropRaised)
private
  move : Nat → Ren
  move zero = suc
  move (suc n) = liftR inner (move n)
  put : Nat → Term → Sub
  put zero x = single x
  put (suc n) x = liftS inner (put n x)
  insert : ∀ n t → ren (move n) (up n t) ≡ up (suc n) t
  insert zero t = refl
  insert (suc n) t = renWeaken (move n) (up n t) ∙ cong (ren suc) (insert n t)
  remove : ∀ n x t → sub (put n x) (up (suc n) t) ≡ up n t
  remove zero x t = dropRaised x t
  remove (suc n) x t = expandShift (put n x) (put (suc n) x) (λ _ → refl) (up (suc n) t)
    ∙ cong (ren suc) (remove n x t)

  placed : ∀ f b p q → sub (single q) (sub (put 1 p)
    (sub (put 2 b) (ren (move 3) (up 6 f)))) ≡ up 4 f
  placed f b p q = cong (λ t → sub (single q) (sub (put 1 p) (sub (put 2 b) t))) (insert 3 (up 3 f))
    ∙ (cong (λ t → sub (single q) (sub (put 1 p) t)) (remove 2 b (up 4 f))
    ∙ (cong (sub (single q)) (remove 1 p (up 4 f)) ∙ dropRaised q (up 4 f)))

left : ∀ {A B : Set} → Both A B → A
left (both a _) = a

module At (fn : Term) where
  Δ = param scope (make fn)

  lift : ∀ {t A} → Γ ⊢ t ∶ A → Δ ⊢ up 4 t ∶ up 4 A
  lift p = renameTyped weakenP (renameTyped weakenP (renameTyped weakenP (renameTyped weakenP p)))

  W : Term → Term
  W t = atEndpoints (var 3) (up 4 Q.B) (up 4 t) (up 4 Q.yes)
  w = App (App (var 2) (up 4 Q.B)) (up 4 Q.yes)
  carrier : Δ ⊢ up 4 Q.B ∶ U 0
  carrier = lift (renameTyped (include 5 Γ {Base.Γ} refl) Flags.formed)

  formed : ∀ {t} → Γ ⊢ t ∶ Q.B → Δ ⊢ W t ∶ U 0
  formed p = apply′ (apply′ (apply′ (variable′ (skipP (skipP (skipP hereP)))) carrier)
    (lift p)) (lift (E.output true))

  witness : Δ ⊢ w ∶ W Q.yes
  witness = apply′ (apply′ (variable′ (skipP (skipP hereP))) carrier) (lift (E.output true))

  open import NeutralConversion using (decompose; argument)
  open import LocalDefinitions using (expanded)
  wrong : Δ ⊢ w ∶ W Q.no → Empty
  wrong p = clash (expanded (left (Endpoints.necessary witness (variableHead 3) p)))
    where
      open import FunctionConversion using (_≈_)
      clash : ∀ {x y} → App (var 15) x ≈ App (var 16) y → Empty
      clash e with decompose (applied (variableHead 15)) (applied (variableHead 16)) e
      ... | argument () _

  open import ScalarInstall using (cast)

  prefix : ∀ {b} → Δ ⊢ b ∶ var 18 → ∀ p q →
    Δ ⊢ App (App (App (var 0) b) (up 4 (integer p))) (up 4 (num q)) ∶
      Pi (W (App (App fn (integer p)) (num q))) (App (var 2) (ren suc b))
  prefix {b} key p q = cast (cong₂ Pi goal result)
    (apply′ (apply′ (apply′ (variable′ hereP) key) (lift (E.signed p))) (lift (E.natural q)))
    where
      x = up 4 (integer p)
      y = up 4 (num q)
      goal = cong₂ (λ f a → atEndpoints (var 3) (up 4 Q.B) (App (App f a) y) (up 4 Q.yes))
        (placed fn b x y) (dropRaised y x)
      result = cong (App (var 2)) (cong (sub (put 1 y)) (remove 2 x b) ∙ remove 1 y b)

open import Agda.Builtin.Nat using (_+_)
open import KeyPayloads using (instanceAt)
open import ArithmeticSteps using (checkAt)
open import OctetKeys using (term)
import PreludeSites as Sites

-- Read the brand at Make and compare it with the exported Rat field.
brand = App (ren (λ i → 19 + i) (instanceAt 12)) (var 0)
brandOK : Γ ⊢ brand ∶ var 14
brandOK = term (checkAt (var 14) brand) refl

sameBrand : embed (ren (λ i → 33 + i) brand) ≡ Sites.key (Sites.binder Sites.rational)
sameBrand = cong (λ h → R.App (embed h) (R.var 33))
  (renRen (λ i → 33 + i) (λ i → 19 + i) (λ i → 52 + i) (λ _ → refl) (instanceAt 12))

-- Removing the final proof binder leaves the carrier in the public Rat field.
rat = App (var 1) (up 4 brand)
exported : embed (ren (λ i → 29 + i) rat) ≡ Sites.branded (Sites.row Sites.rational)
exported = cong (R.App (R.var 30)) (cong embed (skip (λ i → 29 + i) 4 brand) ∙ sameBrand)
  where
    skip : ∀ ρ n t → ren ρ (up n t) ≡ ren (λ i → ρ (n + i)) t
    skip ρ zero t = refl
    skip ρ (suc n) t = renRen ρ suc (λ i → ρ (suc i)) (λ _ → refl) (up n t)
      ∙ skip (λ i → ρ (suc i)) n t

open import ArithmeticSteps using (module Steps)
open Steps using (_↝_)
open import ArithmeticPreservation using (preserves)
open import RationalLiteral using (Signed; nonnegative; negative; isOne; Canonical; valid-sound)
open import Agda.Builtin.Bool using (Bool)
open import FunctionNormalization using (absurd)
open import FunctionTyping using (convert)
import BoundedEuclid as B
import FunctionChecking as C
open import RationalEvaluation using (ask; module With) renaming (test to substituteGcd)

import RawDefinitions true as D

-- Change only the conversion relation in an existing typing derivation.
module Extend {C : D.Env → R.Term → R.Term → Set}
              (includeIn : ∀ {e A B} → D.In e A B → C e A B) where
  module J = T.Judgments C
  mutual
    copy : ∀ {g t A} → g T.⊢ t ∶ A → g J.⊢ t ∶ A
    copy (T.variable′ x) = J.variable′ x
    copy (T.universe′ i) = J.universe′ i
    copy (T.product a b) = J.product (copy a) (copy b)
    copy (T.lambda a b t) = J.lambda (copy a) (copy b) (copy t)
    copy (T.apply′ f x) = J.apply′ (copy f) (copy x)
    copy (T.let′ a x t) = J.let′ (copy a) (copy x) (copy t)
    copy (T.convert t b p) = J.convert (copy t) (copy b) (includeIn p)
    copy (T.table′ r) = J.table′ (row r)
    copy (T.literal′ r t p c xs) = J.literal′ (row r) (copy t) (includeIn p) c (entries xs)
    copy (T.get′ r t p) = J.get′ (row r) (copy t) p

    row : ∀ {e g ks A i} → T.Row e g ks A i → J.Row e g ks A i
    row T.emptyRow = J.emptyRow
    row (T.column f a b) = J.column f (copy a) (row b)

    entries : ∀ {e g js xs A} → T.Entries e g js xs A → J.Entries e g js xs A
    entries T.complete = J.complete
    entries (T.value p x xs) = J.value p (copy x) (entries xs)

-- The fourth argument is checked at the type reached by the arithmetic trace.
module Replay (f : Term) (ok : L.prefix ⊢ f ∶ up 1 P.testType)
              (linked : ren suc f ≡ substituteGcd E.term) where
  module Eval = E.Installed f ok
  open At Eval.fn
  installed : before 29 Eval.A.Δ ≡ just (Emb.context Δ)
  installed = Link.installed f ok

  data TypeReplay : R.Term → R.Term → Set where
    underEq : ∀ {x y} → Γ ⊢ x ∶ Q.B → x ↝ y → TypeReplay (embed (W x)) (embed (W y))

  types : ∀ {A B} → TypeReplay A B → Both (Emb.context Δ T.⊢ A ∶ embed (U 0))
    (Emb.context Δ T.⊢ B ∶ embed (U 0))
  types (underEq a trace) = both (Emb.typed {Γ = Δ} (formed a))
    (Emb.typed {Γ = Δ} (formed (preserves trace a)))

  ctor : Signed → Nat → Term
  ctor p q = App (App (App (var 0) (up 4 brand)) (up 4 (integer p))) (up 4 (num q))
  required : Signed → Nat → R.Term
  required p q = embed (W (Eval.runTest p q))
  final : Bool → R.Term
  final b = embed (W (flag b))
  result = embed (ren suc rat)
  returns : R._[_] result (embed w) ≡ embed rat
  returns = sym (TargetEmbedding.instantiate (ren suc rat) w) ∙ cong embed (dropRaised w rat)

  firstThree : ∀ p q → Emb.context Δ T.⊢ embed (ctor p q) ∶ R.Pi (required p q) result
  firstThree p q = Emb.typed {Γ = Δ} (prefix (lift brandOK) p q)

  -- Use the result of the finite iteration, before comparing it with gcd.
  module Run = With E.term E.checked E.bounded (λ a k → E.execute a (suc k))
  answer = L.Arithmetic.accepts E.bounded
  agrees : L.Arithmetic.Agrees E.bounded
  agrees a k = cong isOne (B.agrees a (suc k))

  evaluate : ∀ p q → TypeReplay (required p q) (final (answer p q))
  evaluate p q = underEq (Eval.input p q) (start linked (Run.outcome p q))
    where
      start : ∀ {x y} → x ≡ y → ask y (integer p) (num q) ↝ flag (answer p q) →
        ask x (integer p) (num q) ↝ flag (answer p q)
      start refl tr = tr

  -- Compare the normalized demand with the supplied Refl in the record fragment.
  Proves : Bool → Set
  Proves b = Emb.context Δ T.⊢ embed w ∶ final b

  yes : Proves true
  yes = Emb.typed {Γ = Δ} witness

  no : Proves false → Empty
  no p = wrong (convert witness (formed (E.output false))
    (Emb.reflectIn Δ (W Q.yes) (W Q.no) (T.unique yes p)))

  Checks : Signed → Nat → Set
  Checks p q = Proves (answer p q)

  decide : ∀ b → C.Decide (Proves b)
  decide true = C.yes yes
  decide false = C.no no

  check : ∀ p q → C.Decide (Checks p q)
  check p q = decide (answer p q)

  accepts : ∀ p q → Canonical p q → Checks p q
  accepts p q c = supply (answer p q) (L.Arithmetic.accepts-reduced E.bounded agrees p q c)
    where
      supply : ∀ b → b ≡ true → Proves b
      supply true refl = yes

  sound : ∀ p q → Checks p q → Canonical p q
  sound p q c = L.Arithmetic.only-reduced E.bounded agrees p q (onlyTrue (answer p q) c)
    where
      onlyTrue : ∀ b → Proves b → b ≡ true
      onlyTrue true _ = refl
      onlyTrue false w′ = absurd (no w′)

  -- A checker can use this derivation if it validates this trace for conversion.
  module Call (p : Signed) (q : Nat) {Compare : D.Env → R.Term → R.Term → Set}
    (ordinary : ∀ {e A B} → D.In e A B → Compare e A B)
    (replay : TypeReplay (required p q) (final (answer p q)) →
      Compare (T.env (Emb.context Δ)) (final (answer p q)) (required p q)) where
    open Extend {Compare} ordinary
    finish : Checks p q → Emb.context Δ J.⊢ R.App (embed (ctor p q)) (embed w) ∶ embed rat
    finish proof = atRat returns (J.apply′ (copy (firstThree p q))
      (J.convert (copy proof) (copy (left (types tr))) (replay tr)))
      where
        tr = evaluate p q
        atRat : ∀ {t A B} → A ≡ B → Emb.context Δ J.⊢ t ∶ A → Emb.context Δ J.⊢ t ∶ B
        atRat refl e = e

module Standard = Replay L.body L.bodyOK E.same
open Standard using (Checks; accepts; sound)

minusHalf : Checks (negative 0) 2
minusHalf = accepts (negative 0) 2 (valid-sound _ _ refl)
unreduced : Checks (nonnegative 2) 4 → Empty
unreduced c = Standard.no c
zeroDenominator : ∀ p → Checks p 0 → Empty
zeroDenominator p c = Standard.no c
