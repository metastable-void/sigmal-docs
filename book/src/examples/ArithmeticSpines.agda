{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ArithmeticSpines where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Nat using (_+_)
open import RawTerms true
open import RawConversion true using (U; both)
open import RawTyping true using (Context; param; local; env; Lookup; hereP; skipP; skipD; _⊢_∶_)
import RawTyping true as T
import RawDefinitions true as D
import FunctionTerms as F
open import ArithmeticScope using (Prefix; Fixed; placed; module With)
open import ArithmeticSubstitution using (module Under)
open import PreludeExports using (shift; earlier)
import ArithmeticPreservation as Pr
import ArithmeticSteps as R
open import ArithmeticInstances as I using (Checked; module Caller; module B; module P)

-- A substitution can change any later argument, including its type.
-- The operator still comes from the declarations through Make.
data Head (k : Nat) : Term → Set where
  slot : ∀ i → Head k (var (k + i))
  arg : ∀ {f x} → Head k f → Head k (App f x)

-- The four calls are headed by the installed Nat and Int eliminators.
foldHead : ∀ x → Head 4 (App B.fold x)
foldHead x = arg (arg (arg (arg (slot 9))))

signHead : ∀ f → Head 1 (P.magnitude f)
signHead f = arg (arg (arg (arg (slot 5))))

private
  changeType : ∀ {Δ t A B} → A ≡ B → Δ ⊢ t ∶ A → Δ ⊢ t ∶ B
  changeType refl p = p

  keep : ∀ k j Γ Δ σ → Prefix k Γ → Prefix j Δ → Fixed k j σ →
         ∀ i {A} → Lookup Γ (k + i) A → Δ ⊢ var (j + i) ∶ sub σ A
  keep zero j Γ Δ σ refl p fixed i {A} q =
    changeType (sym (subSub σ var (shift j) fixed A) ∙ cong (sub σ) (subId var (λ _ → refl) A))
      (T.Assigns.typed (earlier j Δ p) q)
  keep (suc k) j (param Γ _) Δ σ p q fixed i (skipP {B = B} l) =
    changeType (sym (subRen σ suc (λ n → σ (suc n)) (λ _ → refl) B))
      (keep k j Γ Δ (λ n → σ (suc n)) p q fixed i l)
  keep (suc k) j (local Γ _ _) Δ σ p q fixed i (skipD {B = B} l) =
    changeType (sym (subRen σ suc (λ n → σ (suc n)) (λ _ → refl) B))
      (keep k j Γ Δ (λ n → σ (suc n)) p q fixed i l)

module Using (Law : F.Term → F.Term → Set) where
  open With Law using (module J; Compare; ordinary; copy; cast)
  open Under Law using (Gives; module Gives; substitute)
  open Gives

  -- Only conversions on the way to the next application need ordinary evidence.
  data Spine (Γ : Context) : Term → Term → Set where
    start : ∀ {i A} → Γ ⊢ var i ∶ A → Spine Γ (var i) A
    apply : ∀ {f x A B} → Spine Γ f (Pi A B) → Γ J.⊢ x ∶ A → Spine Γ (App f x) (B [ x ])
    change : ∀ {t A B i} → Spine Γ t A → Γ J.⊢ B ∶ U i → D.In (env Γ) A B → Spine Γ t B

  erase : ∀ {Γ t A} → Spine Γ t A → Γ J.⊢ t ∶ A
  erase (start p) = copy p
  erase (apply f x) = J.apply′ (erase f) x
  erase (change t b c) = J.convert (erase t) b (ordinary c)

  unique : ∀ {Γ t A B} → Spine Γ t A → Spine Γ t B → D.In (env Γ) A B
  unique (change p _ c) q = D.trans (D.reverse c) (unique p q)
  unique p (change q _ c) = D.trans (unique p q) c
  unique (start p) (start q) = T.unique p q
  unique (apply {x = x} f _) (apply g _) with D.localPiInjective (unique f g)
  ... | both _ b = D.substIn (single x) (D.supply x) b

  argument : ∀ l {Γ A x} → Prefix l Γ → Γ J.⊢ x ∶ A → Gives (param Γ A) Γ (single x)
  k (argument l p x) = suc l
  j (argument l p x) = l
  source (argument l p x) = p
  target (argument l p x) = p
  fixed (argument l p x) i = refl
  defs (argument l {x = x} p a) = D.supply x
  typed (argument l {A = A} {x} p a) hereP = cast (sym (D.dropRaised x A)) a
  typed (argument l {x = x} p a) (skipP {B = B} q) = cast (sym (D.dropRaised x B)) (J.variable′ q)

  formed : ∀ l {Γ t A} → Prefix l Γ → T.Valid Γ → Spine Γ t A → J.Formed Γ A
  formed l p g (start t) = J.atLevel _ (copy (T.Formed.formation (T.typeFormed g t)))
  formed l p g (apply f x) with J.productParts (J.Formed.formation (formed l p g f))
  ... | both _ (J.atLevel i b) = J.atLevel i (substitute (argument l p x) b)
  formed l p g (change _ b _) = J.atLevel _ b

  specialize : ∀ {Γ Δ σ t A} (m : Gives Γ Δ σ) → Head (k m) t → Γ ⊢ t ∶ A →
               Spine Δ (sub σ t) (sub σ A)
  specialize m h (T.convert t b c) = change (specialize m h t) (substitute m (copy b))
    (D.substIn _ (defs m) c)
  specialize {Γ} {Δ} {σ} m (slot i) (T.variable′ p) rewrite fixed m i =
    start (keep (k m) (j m) Γ Δ σ (source m) (target m) (fixed m) i p)
  specialize {σ = σ} m (arg h) (T.apply′ {B = B} {a = a} f x) rewrite subSingle σ B a =
    apply (specialize m h f) (substitute m (copy x))
  specialize m () (T.table′ T.emptyRow)
  specialize m () (T.table′ (T.column _ _ _))

  -- The final expression can have any number of arithmetic conversions.
  data Result (Γ : Context) (t : Term) : Term → Set where
    done : ∀ {A} → Spine Γ t A → Result Γ t A
    convert : ∀ {A B i} → Result Γ t A → Γ J.⊢ B ∶ U i → Compare (env Γ) A B → Result Γ t B

  input : ∀ {Γ t A} → Result Γ t A → Γ J.⊢ t ∶ A
  input (done p) = erase p
  input (convert p b c) = J.convert (input p) b c

  preserve : ∀ l {Γ t u A B} → Prefix l Γ → T.Valid Γ → Spine Γ t A →
             Γ J.⊢ u ∶ A → Result Γ t B → Γ J.⊢ u ∶ B
  preserve l p g r u (done t) =
    J.convert u (J.Formed.formation (formed l p g t)) (ordinary (unique r t))
  preserve l p g r u (convert t b c) = J.convert (preserve l p g r u t) b c

  step : ∀ {Γ Δ σ t u A B} (m : Gives Γ Δ σ) → T.Valid Δ → Head (k m) t →
         Checked D.In Γ t u A → Result Δ (sub σ t) B → Δ J.⊢ sub σ u ∶ B
  step m g h e = preserve (j m) (target m) g (specialize m h (Checked.input e))
    (Checked.output (Caller.specialize Law m e))

  module At (l : Nat) (Γ : T.Context) (pf : Prefix l Γ) (g : T.Valid Γ) where
    open Caller.At Law l Γ pf using (args; nat; signed; fold)

    pos : ∀ {n C} → Γ J.⊢ n ∶ nat → Result Γ (App (placed l R.Steps.abs) (App (placed l Pr.plus) n)) C →
      Γ J.⊢ n ∶ C
    pos a = step (signed a) g (signHead Pr.plus) I.positive

    neg : ∀ {n C} → Γ J.⊢ n ∶ nat → Result Γ (App (placed l R.Steps.abs) (App (placed l Pr.minus) n)) C →
      Γ J.⊢ App (placed l R.S) n ∶ C
    neg a = step (signed a) g (signHead Pr.minus) I.negative

    module Cases {T z h n} (a : Γ J.⊢ T ∶ U 0) (b : Γ J.⊢ z ∶ T)
      (c : Γ J.⊢ h ∶ Caller.At.step Law l Γ pf T) (d : Γ J.⊢ n ∶ nat) where
      σ = args T z h n
      run : Term → Term
      run x = App (sub σ B.fold) x
      initial : ∀ {C} → Result Γ (run (placed l R.Z)) C → Γ J.⊢ z ∶ C
      initial = step (fold a b c d) g (foldHead (placed 4 R.Z)) I.initial
      advance : ∀ {C} → Result Γ (run (App (placed l R.S) n)) C → Γ J.⊢ App (App h n) (run n) ∶ C
      advance = step (fold a b c d) g (foldHead (App (placed 4 R.S) B.n)) I.advance
