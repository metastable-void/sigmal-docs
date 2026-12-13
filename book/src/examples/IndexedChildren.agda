{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module IndexedChildren where

open import Agda.Builtin.Nat using (_+_)
open import FunctionTerms
open import Agda.Builtin.Sigma using (_,_)
open import FunctionTyping using (Valid; param✓; renameTyped; weakenP; _⊢_∶_; apply′;
                                 Formed; atLevel; typeFormed; productParts; Assigns; substitute)
open import FunctionBinders using (Header; result; bind; signature; subHeader; sub-signature;
                                   bodyContext; bodyType; underHeader)
open import ConstructorExport using (arity)
open import LocalDefinitions using (dropRaised)
open import FunctionConversion using (U; Both; both)
open import FunctionChildren using (Rec; shift; inside; goal; body; sub-inside;
                                    sub-goal; sub-body; goal-formed; body-typed; call; call-typed)
open import FunctionNormalization using (termEq)
open import FunctionChecking using (yes; no; Typed; Applied; callParts; argumentAt)
open import LocalUnfolding using (plusSuccessor)
open import ConstructorScope using (suc-injective)
open import FamilyConstructors using (Spine; head; more; arguments; agreement; prefix;
                                      Child; direct; under; mapList)

apps : Term → List Term → Term
apps f [] = f
apps f (x ∷ xs) = apps (App f x) xs

rebuild : ∀ {i n F} (s : Spine i n F) xs → apps (var i) (arguments s xs) ≡ apps F xs
rebuild head xs = refl
rebuild (more {a = a} s _) xs = rebuild s (a ∷ xs)

fixed : Nat → Nat → Term → Term
fixed zero l T = T
fixed (suc p) l T = fixed p l (App T (var (l + p)))

drop : Nat → List Term → List Term
drop zero xs = xs
drop (suc _) [] = []
drop (suc p) (_ ∷ xs) = drop p xs

-- Only the arguments after the verified uniform prefix enter the motive.
split : ∀ p l T xs → agreement p l xs ≡ p →
        apps (fixed p l T) (drop p xs) ≡ apps T xs
split zero l T xs _ = refl
split (suc p) l T [] ()
split (suc p) l T (a ∷ xs) with termEq a (var (l + p))
... | no _ = λ ()
... | yes refl = λ eq → split p l (App T (var (l + p))) xs (suc-injective eq)

family : Nat → Nat → Term
family p l = fixed p l (var (l + p))

weaken-fixed : ∀ p l T → ren suc (fixed p l T) ≡ fixed p (suc l) (ren suc T)
weaken-fixed zero l T = refl
weaken-fixed (suc p) l T = weaken-fixed p l (App T (var (l + p)))

-- Indices refer to the scope under all arguments of the field.
indices : ∀ {i w h} → Nat → Child i w h → List Term
indices p (direct s) = drop p (arguments s [])
indices p (under _ c) = indices p c

endpoint : ∀ p n l {h} (c : Child (l + p) (p + n) h) → prefix p l c ≡ p →
           apps (inside h (family p l)) (indices p c) ≡ bodyType h
endpoint p n l (direct s) eq =
  split p l (var (l + p)) (arguments s []) eq ∙ rebuild s []
endpoint p n l (under _ c) eq rewrite weaken-fixed p l (var (l + p)) =
  endpoint p n (suc l) c eq

size : List Term → Nat
size [] = zero
size (_ ∷ xs) = suc (size xs)

length-args : ∀ {i n F} (s : Spine i n F) xs → size (arguments s xs) ≡ n + size xs
length-args head xs = refl
length-args (more {n} {a = a} s _) xs = length-args s (a ∷ xs) ∙ plusSuccessor n (size xs)

length-drop : ∀ p n xs → size xs ≡ p + n → size (drop p xs) ≡ n
length-drop zero n xs e = e
length-drop (suc p) n [] ()
length-drop (suc p) n (x ∷ xs) e = length-drop p n xs (suc-injective e)

length-indices : ∀ p n {i h} (c : Child i (p + n) h) → size (indices p c) ≡ n
length-indices p n (direct s) = length-drop p n (arguments s []) (length-args s [] ∙ plus-zero (p + n))
  where
    plus-zero : ∀ m → m + 0 ≡ m
    plus-zero zero = refl
    plus-zero (suc m) = cong suc (plus-zero m)
length-indices p n (under _ c) = length-indices p n c

-- Recover the first argument's typing from a well-typed family application.
first : ∀ {Γ f x A B C} → Valid Γ → Γ ⊢ f ∶ Pi A B → Γ ⊢ App f x ∶ C → Γ ⊢ x ∶ A
first g f p with productParts (Formed.formation (typeFormed g f))
... | both (atLevel _ a) _ = argumentAt a f p

head-typed : ∀ {Γ} f xs → Typed Γ (apps f xs) → Typed Γ f
head-typed f [] p = p
head-typed f (x ∷ xs) p with head-typed (App f x) xs p
... | _ , q = _ , Applied.operator (callParts q)

motiveTy : Header → Term → Nat → Term
motiveTy (result _) T j = Pi T (U j)
motiveTy (bind A ix) T j = Pi A (motiveTy ix (call T) j)

recTy : Header → Term → Term → Term
recTy (result _) T M = Rec T M
recTy (bind A ix) T M = Pi A (recTy ix (call T) (call M))

sub-motive : ∀ σ ix T j → sub σ (motiveTy ix T j) ≡ motiveTy (subHeader σ ix) (sub σ T) j
sub-motive σ (result _) T j = refl
sub-motive σ (bind _ ix) T j rewrite sub-motive (liftS inner σ) ix (call T) j | shift σ T = refl

sub-rec : ∀ σ ix T M → sub σ (recTy ix T M) ≡ recTy (subHeader σ ix) (sub σ T) (sub σ M)
sub-rec σ (result _) T M rewrite shift σ M = refl
sub-rec σ (bind _ ix) T M rewrite sub-rec (liftS inner σ) ix (call T) (call M)
                                | shift σ T | shift σ M = refl

count : ∀ σ ix → arity (subHeader σ ix) ≡ arity ix
count σ (result _) = refl
count σ (bind _ ix) = cong suc (count (liftS inner σ) ix)

-- The next index domain may mention every index already supplied.
specialize-motive : ∀ {Γ T M j} ix xs → Valid Γ → arity ix ≡ size xs →
                    Γ ⊢ T ∶ signature ix → Typed Γ (apps T xs) →
                    Γ ⊢ M ∶ motiveTy ix T j → Γ ⊢ apps M xs ∶ Pi (apps T xs) (U j)
specialize-motive (result _) [] g eq t p m = m
specialize-motive (result _) (_ ∷ _) g () t p m
specialize-motive (bind _ _) [] g () t p m
specialize-motive {T = T} {j = j} (bind A ix) (x ∷ xs) g eq t p m with head-typed (App T x) xs p
... | _ , q with first g t q
...   | a with apply′ t a | apply′ m a
...     | f | b rewrite sub-signature (single x) ix | sub-motive (single x) ix (call T) j | dropRaised x T =
  specialize-motive (subHeader (single x) ix) xs g (count (single x) ix ∙ suc-injective eq) f p b

specialize-rec : ∀ {Γ T M rec} ix xs → Valid Γ → arity ix ≡ size xs →
                 Γ ⊢ T ∶ signature ix → Typed Γ (apps T xs) →
                 Γ ⊢ rec ∶ recTy ix T M → Γ ⊢ apps rec xs ∶ Rec (apps T xs) (apps M xs)
specialize-rec (result _) [] g eq t p r = r
specialize-rec (result _) (_ ∷ _) g () t p r
specialize-rec (bind _ _) [] g () t p r
specialize-rec {T = T} {M} (bind A ix) (x ∷ xs) g eq t p r with head-typed (App T x) xs p
... | _ , q with first g t q
...   | a with apply′ t a | apply′ r a
...     | f | b rewrite sub-signature (single x) ix | sub-rec (single x) ix (call T) (call M)
                      | dropRaised x T | dropRaised x M =
  specialize-rec {M = App M x} (subHeader (single x) ix) xs g (count (single x) ix ∙ suc-injective eq) f p b

-- Carry the family, motive and recursor from the branch to the innermost scope.
place : Header → Sub
place h i = inside h (var i)

placed : ∀ h t → sub (place h) t ≡ inside h t
placed (result _) t = subId var (λ _ → refl) t
placed (bind A h) t = sym (subRen (place h) suc (place (bind A h)) (λ _ → refl) t) ∙ placed h (ren suc t)

weaken : ∀ {Γ t A} h → Γ ⊢ t ∶ A → bodyContext Γ h ⊢ inside h t ∶ inside h A
weaken (result _) t = t
weaken (bind _ h) t = weaken h (renameTyped weakenP t)

inside-signature : ∀ {Γ T} h ix → Γ ⊢ T ∶ signature ix →
                   bodyContext Γ h ⊢ inside h T ∶ signature (subHeader (place h) ix)
inside-signature h ix t with weaken h t
... | p rewrite sym (placed h (signature ix)) | sub-signature (place h) ix = p

inside-motive : ∀ {Γ T M j} h ix → Γ ⊢ M ∶ motiveTy ix T j →
                bodyContext Γ h ⊢ inside h M ∶ motiveTy (subHeader (place h) ix) (inside h T) j
inside-motive {T = T} {j = j} h ix t with weaken h t
... | p rewrite sym (placed h (motiveTy ix T j)) | sub-motive (place h) ix T j | placed h T = p

inside-rec : ∀ {Γ T M rec} h ix → Γ ⊢ rec ∶ recTy ix T M →
             bodyContext Γ h ⊢ inside h rec ∶ recTy (subHeader (place h) ix) (inside h T) (inside h M)
inside-rec {T = T} {M} h ix t with weaken h t
... | p rewrite sym (placed h (recTy ix T M)) | sub-rec (place h) ix T M | placed h T | placed h M = p

saturated : Header → Term → Term
saturated (result _) f = f
saturated (bind _ h) f = saturated h (call f)

leaf : ∀ {Γ f} h → Valid Γ → Γ ⊢ f ∶ signature h →
       Both (Valid (bodyContext Γ h)) (bodyContext Γ h ⊢ saturated h f ∶ bodyType h)
leaf (result _) g v = both g v
leaf (bind _ h) g v with productParts (Formed.formation (typeFormed g v))
... | both (atLevel _ a) _ = leaf h (param✓ g a) (call-typed v)

at : Header → List Term → Term → Term
at h xs t = apps (inside h t) xs

hypType : Header → List Term → Term → Term → Term
hypType h xs M = goal h (at h xs M)

hypTerm : Header → List Term → Term → Term → Term → Term
hypTerm h xs M rec = body h (at h xs M) (at h xs rec)

module Generate {Γ T f} (h ix : Header) (xs : List Term)
                (g : Valid Γ) (v : Γ ⊢ f ∶ signature h) (t : Γ ⊢ T ∶ signature ix)
                (length : arity ix ≡ size xs) (endpoint-ok : at h xs T ≡ bodyType h) where
  valid = leaf h g v
  arity-ok = count (place h) ix ∙ length
  applied : Typed (bodyContext Γ h) (at h xs T)
  applied rewrite endpoint-ok with valid
  ... | both g′ p = _ , Formed.formation (typeFormed g′ p)

  formed : ∀ {M j} → Γ ⊢ M ∶ motiveTy ix T j → Formed Γ (hypType h xs M f)
  formed {M} {j} m with valid
  ... | both g′ _ with specialize-motive (subHeader (place h) ix) xs g′ arity-ok
                         (inside-signature h ix t) applied (inside-motive {T = T} {j = j} h ix m)
  ...   | q rewrite endpoint-ok = goal-formed h g q v

  correct : ∀ {M rec} → Γ ⊢ rec ∶ recTy ix T M → Γ ⊢ hypTerm h xs M rec f ∶ hypType h xs M f
  correct {M} r with valid
  ... | both g′ _ with specialize-rec {M = inside h M} (subHeader (place h) ix) xs g′ arity-ok
                         (inside-signature h ix t) applied (inside-rec {T = T} {M} h ix r)
  ...   | q rewrite endpoint-ok = body-typed {M = at h xs M} h g q v

-- A substitution can replace the family variable with a partial application.
-- Transport the original split instead of parsing the new head.
sub-apps : ∀ σ t xs → sub σ (apps t xs) ≡ apps (sub σ t) (mapList (sub σ) xs)
sub-apps σ t [] = refl
sub-apps σ t (x ∷ xs) = sub-apps σ (App t x) xs

sub-indices : Sub → Header → List Term → List Term
sub-indices σ h = mapList (sub (underHeader σ h))

sub-at : ∀ σ h xs t → sub (underHeader σ h) (at h xs t) ≡
         at (subHeader σ h) (sub-indices σ h xs) (sub σ t)
sub-at σ h xs t rewrite sub-apps (underHeader σ h) (inside h t) xs | sub-inside σ h t = refl

sub-result : ∀ σ h → sub (underHeader σ h) (bodyType h) ≡ bodyType (subHeader σ h)
sub-result σ (result _) = refl
sub-result σ (bind _ h) = sub-result (liftS inner σ) h

sub-child : ∀ σ h xs T → at h xs T ≡ bodyType h →
            at (subHeader σ h) (sub-indices σ h xs) (sub σ T) ≡ bodyType (subHeader σ h)
sub-child σ h xs T e = sym (sub-at σ h xs T) ∙ (cong (sub (underHeader σ h)) e ∙ sub-result σ h)

sub-type : ∀ σ h xs M f →
           sub σ (hypType h xs M f) ≡ hypType (subHeader σ h) (sub-indices σ h xs) (sub σ M) (sub σ f)
sub-type σ h xs M f rewrite sub-goal σ h (at h xs M) f | sub-at σ h xs M = refl

sub-term : ∀ σ h xs M rec f → sub σ (hypTerm h xs M rec f) ≡
           hypTerm (subHeader σ h) (sub-indices σ h xs) (sub σ M) (sub σ rec) (sub σ f)
sub-term σ h xs M rec f
  rewrite sub-body σ h (at h xs M) (at h xs rec) f | sub-at σ h xs M | sub-at σ h xs rec = refl

size-map : ∀ σ xs → size (mapList (sub σ) xs) ≡ size xs
size-map σ [] = refl
size-map σ (_ ∷ xs) = cong suc (size-map σ xs)

-- The branch type can be formed before the recursor exists.
supply : Sub → Header → List Term → Term → Term → Term → Term
supply σ h xs M f rec = hypTerm (subHeader σ h) (sub-indices σ h xs) (sub σ M) rec (sub σ f)

supply-typed : ∀ {Γ Δ σ T f M rec} h ix xs → Assigns Γ Δ σ → Valid Δ →
               Γ ⊢ f ∶ signature h → Γ ⊢ T ∶ signature ix → arity ix ≡ size xs →
               at h xs T ≡ bodyType h → Δ ⊢ rec ∶ sub σ (recTy ix T M) →
               Δ ⊢ supply σ h xs M f rec ∶ sub σ (hypType h xs M f)
supply-typed {σ = σ} {T} {f} {M} h ix xs a g v t n e r with substitute a v | substitute a t
... | v′ | t′ rewrite sub-signature σ h | sub-signature σ ix | sub-rec σ ix T M | sub-type σ h xs M f =
  Generate.correct (subHeader σ h) (subHeader σ ix) (sub-indices σ h xs) g v′ t′
    (count σ ix ∙ (n ∙ sym (size-map (underHeader σ h) xs))) (sub-child σ h xs T e)
    {M = sub σ M} r

-- If the original context already supplies a recursor, specialize that one.
recheck : ∀ {Γ Δ σ T f M rec} h ix xs → Assigns Γ Δ σ → Valid Δ →
          Γ ⊢ f ∶ signature h → Γ ⊢ T ∶ signature ix → arity ix ≡ size xs →
          at h xs T ≡ bodyType h → Γ ⊢ rec ∶ recTy ix T M →
          Δ ⊢ sub σ (hypTerm h xs M rec f) ∶ sub σ (hypType h xs M f)
recheck {σ = σ} {T} {f} {M} {rec} h ix xs a g v t n e r
  rewrite sub-term σ h xs M rec f =
  supply-typed {M = M} h ix xs a g v t n e (substitute a r)
