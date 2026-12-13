{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module FunctionChildren where

open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import FunctionTerms
open import FunctionTyping using (Context; param; Valid; param✓; _⊢_∶_; variable′; hereP; apply′;
                                 lambda; product; typeFormed; Formed; productParts; atLevel;
                                 renameTyped; weakenP)
open import FunctionConversion using (Both; both; U)
open import FunctionChecking using (yes; no)
open import FunctionNormalization using (termEq)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import FunctionBinders using (Header; bind; signature; subHeader) renaming (result to endAt)
open import LocalDefinitions using (dropRaised; expandShift)
import PositiveFields as P

-- Consume a route from the positivity check, after fixing the uniform parameters.
data Child (T : Term) : P.Route → Header → Set where
  direct : Child T P.child (endAt T)
  under : ∀ {A r h} → Child (ren suc T) r h → Child T (P.argument r) (bind A h)

read : ∀ T F r → Maybe (Σ Header (λ h → Both (signature h ≡ F) (Child T r h)))
read T F P.child with termEq T F
... | yes refl = just (_ , both refl direct)
... | no _ = nothing
read T (Pi A B) (P.argument r) with read (ren suc T) B r
... | just (h , both refl c) = just (bind A h , both refl (under c))
... | nothing = nothing
read _ _ _ = nothing

call : Term → Term
call f = App (ren suc f) (var 0)

hypType : Header → Term → Term → Term
hypType (endAt _) M f = App M f
hypType (bind A h) M f = Pi A (hypType h (ren suc M) (call f))

hypTerm : Header → Term → Term → Term → Term
hypTerm (endAt _) M rec f = App rec f
hypTerm (bind A h) M rec f =
  Lam A (hypType h (ren suc M) (call f)) (hypTerm h (ren suc M) (ren suc rec) (call f))

Rec : Term → Term → Term
Rec T M = Pi T (call M)

-- Applying a weakened function to the newest binder restores its codomain.
cancel : ∀ B → ren (liftR inner suc) B [ var 0 ] ≡ B
cancel B = subRen (single (var 0)) (liftR inner suc) var undo B ∙ subId var (λ _ → refl) B
  where
    undo : ∀ j → single (var 0) (liftR inner suc j) ≡ var j
    undo zero = refl
    undo (suc _) = refl

call-typed : ∀ {Γ f A B} → Γ ⊢ f ∶ Pi A B → param Γ A ⊢ call f ∶ B
call-typed {B = B} p with apply′ (renameTyped weakenP p) (variable′ hereP)
... | result rewrite cancel B = result

-- Form the method type before a recursor is available.
formed : ∀ {Γ T M f r h j} → Child T r h → Valid Γ → Γ ⊢ M ∶ Pi T (U j) →
         Γ ⊢ f ∶ signature h → Formed Γ (hypType h M f)
formed direct g m v = atLevel _ (apply′ m v)
formed (under c) g m v with productParts (Formed.formation (typeFormed g v))
... | both (atLevel _ a) _ = atLevel _ (product a
      (Formed.formation (formed c (param✓ g a) (renameTyped weakenP m) (call-typed v))))

weaken-rec : ∀ {Γ A rec T M} → Γ ⊢ rec ∶ Rec T M →
             param Γ A ⊢ ren suc rec ∶ Rec (ren suc T) (ren suc M)
weaken-rec {M = M} p with renameTyped weakenP p
... | result rewrite renWeaken suc M = result

correct : ∀ {Γ T M rec f r h} → Child T r h → Valid Γ → Γ ⊢ rec ∶ Rec T M → Γ ⊢ f ∶ signature h →
          Γ ⊢ hypTerm h M rec f ∶ hypType h M f
correct {M = M} {f = f} direct g rec-ok v with apply′ rec-ok v
... | result rewrite dropRaised f M = result
correct {M = M} (under c) g rec-ok v with productParts (Formed.formation (typeFormed g v))
... | both (atLevel _ a) _ =
  let g′ = param✓ g a
      body = correct {M = ren suc M} c g′ (weaken-rec {M = M} rec-ok) (call-typed v)
  in lambda a (Formed.formation (typeFormed g′ body)) body

-- Substitution lifts through the generated argument binders.
shift : ∀ σ t → sub (liftS inner σ) (ren suc t) ≡ ren suc (sub σ t)
shift σ = expandShift σ (liftS inner σ) (λ _ → refl)

sub-child : ∀ {T r h} σ → Child T r h → Child (sub σ T) r (subHeader σ h)
sub-child σ direct = direct
sub-child {T} σ (under c) with sub-child (liftS inner σ) c
... | rest rewrite shift σ T = under rest

sub-type : ∀ σ h M f →
           sub σ (hypType h M f) ≡ hypType (subHeader σ h) (sub σ M) (sub σ f)
sub-type σ (endAt _) M f = refl
sub-type σ (bind A h) M f
  rewrite sub-type (liftS inner σ) h (ren suc M) (call f) | shift σ M | shift σ f = refl

sub-term : ∀ σ h M rec f → sub σ (hypTerm h M rec f) ≡
           hypTerm (subHeader σ h) (sub σ M) (sub σ rec) (sub σ f)
sub-term σ (endAt _) M rec f = refl
sub-term σ (bind A h) M rec f
  rewrite sub-type (liftS inner σ) h (ren suc M) (call f)
        | sub-term (liftS inner σ) h (ren suc M) (ren suc rec) (call f)
        | shift σ M | shift σ rec | shift σ f = refl
