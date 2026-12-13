{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module FunctionChildren where

open import FunctionTerms
open import FunctionTyping using (param; Valid; param✓; _⊢_∶_; variable′; hereP; apply′;
                                 lambda; product; typeFormed; Formed; productParts; atLevel;
                                 renameTyped; weakenP)
open import FunctionConversion using (Both; both; U)
open import FunctionBinders using (Header; result; bind; signature; abstraction; subHeader;
                                  sub-signature; bodyContext; bodyType; underHeader)
open import LocalDefinitions using (dropRaised; expandShift)

call : Term → Term
call f = App (ren suc f) (var 0)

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

saturated : Header → Term → Term
saturated (result _) f = f
saturated (bind _ h) f = saturated h (call f)

leaf : ∀ {Γ f} h → Valid Γ → Γ ⊢ f ∶ signature h →
       Both (Valid (bodyContext Γ h)) (bodyContext Γ h ⊢ saturated h f ∶ bodyType h)
leaf (result _) g v = both g v
leaf (bind _ h) g v with productParts (Formed.formation (typeFormed g v))
... | both (atLevel _ a) _ = leaf h (param✓ g a) (call-typed v)

-- Replace only the result. The new type and term both see all arguments.
returns : Header → Term → Header
returns (result _) T = result T
returns (bind A h) T = bind A (returns h T)

close : Header → Term → Term
close h T = signature (returns h T)

wrap : Header → Term → Term → Term
wrap h T = abstraction (returns h T)

close-formed : ∀ {Γ c T} h → Valid Γ → Γ ⊢ c ∶ signature h →
               Formed (bodyContext Γ h) T → Formed Γ (close h T)
close-formed (result _) g v t = t
close-formed (bind A h) g v t with productParts (Formed.formation (typeFormed g v))
... | both (atLevel _ a) _ =
  atLevel _ (product a (Formed.formation (close-formed h (param✓ g a) (call-typed v) t)))

wrap-typed : ∀ {Γ f T t} h → Valid Γ → Γ ⊢ f ∶ signature h →
              bodyContext Γ h ⊢ t ∶ T → Γ ⊢ wrap h T t ∶ close h T
wrap-typed (result _) g p q = q
wrap-typed (bind A h) g p q with productParts (Formed.formation (typeFormed g p))
... | both (atLevel _ a) _ =
  let g′ = param✓ g a
      v = wrap-typed h g′ (call-typed p) q
  in lambda a (Formed.formation (typeFormed g′ v)) v

-- An ordinary recursive child supplies just one result under these binders.
goal : Header → Term → Term → Term
goal h M f = close h (App M (saturated h f))

body : Header → Term → Term → Term → Term
body h M rec f = wrap h (App M (saturated h f)) (App rec (saturated h f))

goal-formed : ∀ {Γ M f j} (h : Header) → Valid Γ →
              bodyContext Γ h ⊢ M ∶ Pi (bodyType h) (U j) →
              Γ ⊢ f ∶ signature h → Formed Γ (goal h M f)
goal-formed h g m v with leaf h g v
... | both _ t = close-formed h g v (atLevel _ (apply′ m t))

body-typed : ∀ {Γ M rec f} (h : Header) → Valid Γ →
             bodyContext Γ h ⊢ rec ∶ Rec (bodyType h) M → Γ ⊢ f ∶ signature h →
             Γ ⊢ body h M rec f ∶ goal h M f
body-typed {M = M} {f = f} h g r v with leaf h g v
... | both _ t with apply′ r t
...   | q rewrite dropRaised (saturated h f) M = wrap-typed h g v q

-- Substitution lifts through the generated argument binders.
shift : ∀ σ t → sub (liftS inner σ) (ren suc t) ≡ ren suc (sub σ t)
shift σ = expandShift σ (liftS inner σ) (λ _ → refl)

sub-inside : ∀ σ h t → sub (underHeader σ h) (inside h t) ≡ inside (subHeader σ h) (sub σ t)
sub-inside σ (result _) t = refl
sub-inside σ (bind _ h) t rewrite sub-inside (liftS inner σ) h (ren suc t) | shift σ t = refl

sub-saturated : ∀ σ h f → sub (underHeader σ h) (saturated h f) ≡ saturated (subHeader σ h) (sub σ f)
sub-saturated σ (result _) f = refl
sub-saturated σ (bind A h) f rewrite sub-saturated (liftS inner σ) h (call f) | shift σ f = refl

sub-returns : ∀ σ h T → subHeader σ (returns h T) ≡ returns (subHeader σ h) (sub (underHeader σ h) T)
sub-returns σ (result _) T = refl
sub-returns σ (bind A h) T rewrite sub-returns (liftS inner σ) h T = refl

sub-wrap : ∀ σ h T t → sub σ (wrap h T t) ≡
            wrap (subHeader σ h) (sub (underHeader σ h) T) (sub (underHeader σ h) t)
sub-wrap σ (result _) T t = refl
sub-wrap σ (bind A h) T t
  rewrite sub-signature (liftS inner σ) (returns h T) | sub-returns (liftS inner σ) h T
        | sub-wrap (liftS inner σ) h T t = refl

sub-goal : ∀ σ h M f → sub σ (goal h M f) ≡
           goal (subHeader σ h) (sub (underHeader σ h) M) (sub σ f)
sub-goal σ h M f rewrite sub-signature σ (returns h (App M (saturated h f)))
                       | sub-returns σ h (App M (saturated h f)) | sub-saturated σ h f = refl

sub-body : ∀ σ h M rec f → sub σ (body h M rec f) ≡
           body (subHeader σ h) (sub (underHeader σ h) M) (sub (underHeader σ h) rec) (sub σ f)
sub-body σ h M rec f
  rewrite sub-wrap σ h (App M (saturated h f)) (App rec (saturated h f)) | sub-saturated σ h f = refl
