{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module NestedPreservation where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (snd; _,_)
open import RawTerms true
open import RawConversion true
open import RawTyping true using (Context; param; local; env; Lookup; hereP; hereD; skipP; skipD;
  Field; head; next)
open import RawDefinitions true using (expand)
open import NestedApplications using (In; compose; reverse) renaming (module Lookup to FieldLookup)
open import NestedConversion using (join)
open import NestedFields using (entry; lookup)
open import NestedTyping
open import NestedTransport
import NestedReduction as Root
open import DeclarationCode using (index)
open import CheckedCodes using (module Encoding)
open Encoding In
open FieldLookup In using (projection)

-- A parallel step in an initializer can be copied at each occurrence
-- of its variable. Other variables keep their old expansions.
expanded : ∀ E {t u} → t ⇒ u → sub (expand E) t ⇒ sub (expand E) u
expanded E = subStep _ _ (λ i → stay _)

equation : ∀ {Γ t u T} → Valid Γ → Γ ⊢ t ∶ T → t ⇒ u → In (env Γ) t u
equation {Γ} g t p = reverse (advance (expanded (env Γ) p) (self g t))

idSub : ∀ t → sub var t ≡ t
idSub = subId var (λ _ → refl)

module Rebind {Γ Δ : Context}
  (use : ∀ {i A} → Lookup Γ i A → Δ ⊢ var i ∶ A)
  (change : ∀ i → expand (env Γ) i ⇒ expand (env Δ) i) where
  open Gives

  same : Gives Γ Δ var
  typed same {A = A} p rewrite idSub A = use p
  after same = var
  codes same = var
  proper same _ = index
  atIndex same i rewrite idSub (expand (env Γ) i) = change i

  term : ∀ {t T} → Γ ⊢ t ∶ T → Δ ⊢ t ∶ T
  term {t} {T} h with substitute same h
  ... | q rewrite idSub t | idSub T = q

  row : ∀ {ks R i} → Row on Γ ks R i → Row on Δ ks R i
  row {R = R} h with subRow same h
  ... | q rewrite idSub R = q

module Param {Γ A C i} (a : Γ ⊢ A ∶ U i) (eq : In (env Γ) A C) where
  use : ∀ {j B} → Lookup (param Γ A) j B → param Γ C ⊢ var j ∶ B
  use hereP = convert (variable′ hereP) (renameTyped weakerP a)
    (moveEq {Γ} {param Γ C} {suc} {C} {A} weakerP (reverse eq))
  use (skipP p) = variable′ (skipP p)
  open Rebind use (λ _ → stay _) public using (term; row)

module Local {Γ A C v w i} (a : Γ ⊢ A ∶ U i) (eq : In (env Γ) A C) (p : v ⇒ w) where
  use : ∀ {j B} → Lookup (local Γ A v) j B → local Γ C w ⊢ var j ∶ B
  use hereD = convert (variable′ hereD) (renameTyped weakerD a)
    (moveEq {Γ} {local Γ C w} {suc} {C} {A} weakerD (reverse eq))
  use (skipD q) = variable′ (skipD q)

  update : ∀ j → expand (env (local Γ A v)) j ⇒ expand (env (local Γ C w)) j
  update zero = renStep suc (expanded (env Γ) p)
  update (suc j) = stay _
  open Rebind use update public using (term)

-- In this step both tails come from the same declaration. The argument
-- changed by reduction, so the keys are in the same order.
retarget : ∀ {Γ js xs R S ks i} → Valid Γ → Entries on Γ js xs R → Row on Γ ks S i →
           R ⇒ S → Entries on Γ js xs S
retarget g complete emptyRow _ = complete
retarget {Γ} g (value p v rest) (column _ a b) (keep (h ▸ d ▸ done)) =
  value p u (retarget g rest (subRow (argument g u) b) (singleStep d (stay _)))
  where
    u = convert v a (join (expanded (env Γ) h then stop) c stop c stop)
      where c = snd (expandedTerm g a)

restore : ∀ {Γ t u A B} → Valid Γ → Γ ⊢ t ∶ A → Γ ⊢ u ∶ B → A ⇒ B → Γ ⊢ u ∶ A
restore g t u p with Root.validType g t
... | atLevel _ a = convert u a (reverse (equation g a p))

receiver : ∀ {Γ ks R i r s k A} → Valid Γ → Row on Γ ks R i → Γ ⊢ r ∶ R →
           Γ ⊢ s ∶ R → Field on r k R A → r ⇒ s → Γ ⊢ Get on k s ∶ A
receiver g h r s f p with declaration h | encode r | encode s | Root.validType g (get′ h r f)
... | _ , d | _ , c | _ , e | atLevel _ a with entry d c f
...   | key , _ with lookup d e key
...     | _ , both q _ = convert (get′ h s q) a (reverse
  (projection g h h r s (self g (table′ h)) (equation g r p) f q))

mutual
  preserve : ∀ {Γ t u T} → Valid Γ → Γ ⊢ t ∶ T → t ⇒ u → Γ ⊢ u ∶ T
  preserve g (convert t b h) p = convert (preserve g t p) b h
  preserve g (variable′ p) atom = variable′ p
  preserve g (universe′ i) (keep done) = universe′ i
  preserve g (product a b) (keep (_▸_ {u = C} p (q ▸ done))) =
    product (preserve g a p) (Param.term {C = C} a (equation g a p) (preserve (param✓ g a) b q))
  preserve g l@(lambda a b t) (keep (_▸_ {u = C} p (q ▸ r ▸ done))) =
    restore g l (lambda (preserve g a p) (change b′) (change body′)) (keep (p ▸ q ▸ done))
    where
      open Param {C = C} a (equation g a p) renaming (term to change)
      b′ = preserve (param✓ g a) b q
      body′ = convert (preserve (param✓ g a) t r) b′ (equation (param✓ g a) b q)
  preserve g t@(apply′ {B = B} f a) (keep (p ▸ q ▸ done)) =
    restore g t (apply′ (preserve g f p) (preserve g a q)) (singleStep (stay B) q)
  preserve g t@(apply′ {B = B} f a) (beta p q) =
    restore g t (Root.beta g (apply′ (preserve g f (keep (stay _ ▸ stay _ ▸ p ▸ done)))
                                      (preserve g a q))) (singleStep (stay B) q)
  preserve g l@(let′ {B = B} a x t) (keep (_▸_ {u = C} p (q ▸ r ▸ done))) =
    restore g l (let′ a′ (convert (preserve g x q) a′ h)
      (Local.term {C = C} a h q (preserve (local✓ g a x) t r))) (singleStep (stay B) q)
    where
      a′ = preserve g a p
      h = equation g a p
  preserve g l@(let′ {A} {B = B} a x t) (zeta q r) =
    restore g l (Root.zeta g (let′ a (preserve g x q)
      (Local.term {C = A} a (self g a) q (preserve (local✓ g a x) t r)))) (singleStep (stay B) q)
  preserve g (table′ {on} h) p = table′ (preserveRow g h p)
  preserve g (literal′ {on} h t eq c es) (keep (p ▸ ps)) =
    convert (literal′ h (preserve g t p) (compose back′ eq) c (entries g h es ps)) t back′
    where back′ = reverse (equation g t p)
  preserve g (get′ {on} h r f) (keep (p ▸ done)) = receiver g h r (preserve g r p) f p
  preserve g (get′ {on} h r f) (projectβ {on} {on} k ps) =
    Root.projection g (receiver g h r (preserve g r step′) f step′) k
    where step′ = keep (stay _ ▸ ps)

  preserveRow : ∀ {Γ ks R S i} → Valid Γ → Row on Γ ks R i → R ⇒ S → Row on Γ ks S i
  preserveRow g emptyRow (keep done) = emptyRow
  preserveRow g (column n a b) (keep (_▸_ {u = C} p (q ▸ done))) =
    column n (preserve g a p) (Param.row {C = C} a (equation g a p) (preserveRow (param✓ g a) b q))

  entries : ∀ {Γ js xs ys ks R i} → Valid Γ → Row on Γ ks R i → Entries on Γ js xs R →
            xs ⇒ᶠ ys → Entries on Γ js ys R
  entries g emptyRow complete _ = complete
  entries g (column _ a b) (value {B = B} p x rest) ps =
    value p y (retarget g (entries g (subRow (argument g x) b) rest ps)
                  (subRow (argument g y) b) (singleStep (stay B) (pickStep p ps)))
    where y = preserve g x (pickStep p ps)

ordinary : ∀ {Γ t u T} → Valid Γ → Γ ⊢ t ∶ T → One t u → Γ ⊢ u ∶ T
ordinary g h p = preserve g h (parallel p)

many : ∀ {Γ t u T} → Valid Γ → Γ ⊢ t ∶ T → Steps t u → Γ ⊢ u ∶ T
many g t stop = t
many g t (p then ps) = many g (preserve g t p) ps

module Test where
  open import NestedExamples using (Δ; direct; method; extract)
  open import NestedConversion using (module Compare)
  open NestedTyping.Example using (R; S; evidence) renaming (direct to directCall)
  open import RawTyping true using (nil)
  open Root.Test using (context; firstKey; secondKey; mapKey)
  open import CompareDeclarations using (module Cases)
  open Cases using (original; swapped)

  -- In a context A, B, f : A → B, the first field is (λ X. X) A.
  delayed = App (Lam (U 0) (U 0) (var 0)) (var 2)
  computation : Δ ⊢ delayed ∶ U 0
  computation = apply′ (lambda (universe′ 0) (universe′ 0) (variable′ hereP))
                       (variable′ (skipP (skipP hereP)))

  input = Rec on (0 ∷ 1 ∷ 2 ∷ []) original (delayed ▹ var 1 ▹ var 0 ▹ end)
  checked : Δ ⊢ input ∶ original
  checked = literal′ R (table′ R) (self context (table′ R)) (λ n → n)
    (value firstKey computation (value secondKey (variable′ (skipP hereP)) (value mapKey f complete)))
    where
      codomain : ∀ {T} → param Δ T ⊢ var 2 ∶ U 0
      codomain = variable′ (skipP (skipP hereP))
      f : Δ ⊢ var 0 ∶ Pi delayed (var 2)
      f = convert (variable′ hereP) (product computation codomain)
          (evidence (Compare.check context (product (variable′ (skipP (skipP hereP))) codomain)
            (product computation codomain) 1))

  fieldChanged : Δ ⊢ direct ∶ original
  fieldChanged = ordinary context checked (inside (later (here contractApp)))

  -- Here f checks at X → B only by unfolding the local definition X.
  D = local Δ (U 0) delayed
  bodyType = Pi (var 0) (var 3)
  body : D ⊢ var 1 ∶ bodyType
  body = convert (variable′ (skipD hereP)) (product (variable′ hereD) b)
    (evidence (Compare.check (local✓ context (universe′ 0) computation)
      (product (variable′ (skipD (skipP (skipP hereP)))) b) (product (variable′ hereD) b) 1))
    where
      b : ∀ {T} → param D T ⊢ var 3 ∶ U 0
      b = variable′ (skipP (skipD (skipP hereP)))

  localChanged : Δ ⊢ Let (U 0) (var 2) (var 1) ∶ (bodyType [ delayed ])
  localChanged = ordinary context (let′ (universe′ 0) computation body)
                  (inside (later (here contractApp)))

  -- The complete forwarding function from the book and its reduct.
  forwarder : nil ⊢ Lam swapped method (App (extract original) (var 0)) ∶ Pi swapped method
  forwarder = lambda (table′ S)
    (product (get′ S (variable′ hereP) (next head)) (get′ S (variable′ (skipP hereP)) head))
    directCall

  underLambda : nil ⊢ Lam swapped method (Get on 2 (var 0)) ∶ Pi swapped method
  underLambda = ordinary nil✓ forwarder (inside (later (later (here contractApp))))
