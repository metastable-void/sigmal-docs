{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module FunctionChildren where

open import FunctionTerms
open import FunctionTyping using (param; Valid; param✓; _⊢_∶_; variable′; hereP; apply′;
                                 lambda; product; typeFormed; Formed; productParts; atLevel;
                                 renameTyped; weakenP)
open import FunctionConversion using (both; U)
open import FunctionBinders using (Header; result; bind; signature; subHeader; bodyContext; bodyType; underHeader)
open import LocalDefinitions using (dropRaised; expandShift)

call : Term → Term
call f = App (ren suc f) (var 0)

-- M and rec have already been applied to the child's indices in the innermost scope.
goal : Header → Term → Term → Term
goal (result _) M f = App M f
goal (bind A h) M f = Pi A (goal h M (call f))

body : Header → Term → Term → Term → Term
body (result _) M rec f = App rec f
body (bind A h) M rec f = Lam A (goal h M (call f)) (body h M rec (call f))

inside : Header → Term → Term
inside (result _) t = t
inside (bind _ h) t = inside h (ren suc t)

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
... | q rewrite cancel B = q

-- A specialized motive and recursor live under all of the field's arguments.
goal-formed : ∀ {Γ M f j} (h : Header) → Valid Γ →
              bodyContext Γ h ⊢ M ∶ Pi (bodyType h) (U j) →
              Γ ⊢ f ∶ signature h → Formed Γ (goal h M f)
goal-formed (result _) g m v = atLevel _ (apply′ m v)
goal-formed (bind _ h) g m v with productParts (Formed.formation (typeFormed g v))
... | both (atLevel _ a) _ = atLevel _ (product a
      (Formed.formation (goal-formed h (param✓ g a) m (call-typed v))))

body-typed : ∀ {Γ M rec f} (h : Header) → Valid Γ →
             bodyContext Γ h ⊢ rec ∶ Rec (bodyType h) M → Γ ⊢ f ∶ signature h →
             Γ ⊢ body h M rec f ∶ goal h M f
body-typed {M = M} {f = f} (result _) g r v with apply′ r v
... | q rewrite dropRaised f M = q
body-typed {M = M} (bind _ h) g r v with productParts (Formed.formation (typeFormed g v))
... | both (atLevel _ a) _ =
  let g′ = param✓ g a
      t = body-typed {M = M} h g′ r (call-typed v)
  in lambda a (Formed.formation (typeFormed g′ t)) t

-- Substitution lifts through the generated argument binders.
shift : ∀ σ t → sub (liftS inner σ) (ren suc t) ≡ ren suc (sub σ t)
shift σ = expandShift σ (liftS inner σ) (λ _ → refl)

sub-inside : ∀ σ h t → sub (underHeader σ h) (inside h t) ≡ inside (subHeader σ h) (sub σ t)
sub-inside σ (result _) t = refl
sub-inside σ (bind _ h) t rewrite sub-inside (liftS inner σ) h (ren suc t) | shift σ t = refl

sub-goal : ∀ σ h M f → sub σ (goal h M f) ≡
           goal (subHeader σ h) (sub (underHeader σ h) M) (sub σ f)
sub-goal σ (result _) M f = refl
sub-goal σ (bind A h) M f rewrite sub-goal (liftS inner σ) h M (call f) | shift σ f = refl

sub-body : ∀ σ h M rec f → sub σ (body h M rec f) ≡
           body (subHeader σ h) (sub (underHeader σ h) M) (sub (underHeader σ h) rec) (sub σ f)
sub-body σ (result _) M rec f = refl
sub-body σ (bind A h) M rec f
  rewrite sub-goal (liftS inner σ) h M (call f)
        | sub-body (liftS inner σ) h M rec (call f) | shift σ f = refl
