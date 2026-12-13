{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ConstructorContexts where

open import Agda.Builtin.Nat using (_+_)
open import Agda.Builtin.Maybe using (just; nothing)
open import Agda.Builtin.Sigma using (_,_)
open import FunctionTerms
open import FunctionBinders using (signature)
open import FunctionChecking using (yes; no)
open import FunctionNormalization using (absurd; termEq)
open import ConstructorScope using (skip; Preimage; varIndex; undo; undo-term; skip-injective)
open import LocalUnfolding using (plusSuccessor)
open import ConstructorExport using (raiseBy; lower; lowered)
open import FamilyConstructors
open Occurrences

-- Insert a binder after the l nearer locals. The family and all p parameters move.
move : ∀ l p → skip l (l + p) ≡ suc (l + p)
move zero p = refl
move (suc l) p = cong suc (move l p)

commute : ∀ l p j → skip (suc (l + p)) (skip l j) ≡ skip l (skip (l + p) j)
commute zero p j = refl
commute (suc l) p zero = refl
commute (suc l) p (suc j) = cong suc (commute l p j)

keep : ∀ l p {x} → Preimage (l + p) x → Preimage (suc (l + p)) (ren (skip l) x)
keep l p (u , refl) = ren (skip l) u ,
  (renRen (skip (suc (l + p))) (skip l) _ (commute l p) u ∙
   sym (renRen (skip l) (skip (l + p)) (λ j → skip l (skip (l + p) j)) (λ _ → refl) u))

pull : ∀ l p j → ren (skip (l + p)) (undo l j) ≡ undo l (skip (suc (l + p)) j)
pull zero p zero = refl
pull zero p (suc j) = refl
pull (suc l) p zero = refl
pull (suc l) p (suc j) = renWeaken (skip (l + p)) (undo l j) ∙ cong (ren suc) (pull l p j)

reflect : ∀ l p x → Preimage (suc (l + p)) (ren (skip l) x) → Preimage (l + p) x
reflect l p x (u , e) = sub (undo l) u , (go ∙ (cong (sub (undo l)) e ∙ undo-term l x))
  where
    go : ren (skip (l + p)) (sub (undo l) u) ≡ sub (undo l) (ren (skip (suc (l + p))) u)
    go = renSub (skip (l + p)) (undo l) _ (pull l p) u ∙
         sym (subRen (undo l) (skip (suc (l + p))) (λ j → undo l (skip (suc (l + p)) j)) (λ _ → refl) u)

lift-spine : ∀ l p {w t} → Spine (l + p) w t → Spine (suc (l + p)) w (ren (skip l) t)
lift-spine l p head rewrite move l p = head
lift-spine l p (more s x) = more (lift-spine l p s) (keep l p x)

lower-spine : ∀ l p {w t} x → Spine (suc (l + p)) w t → ren (skip l) x ≡ t → Spine (l + p) w x
lower-spine l p x head e with skip-injective l {x} {var (l + p)} (e ∙ sym (cong var (move l p)))
... | refl = head
lower-spine l p (App f a) (more s b) refl = more (lower-spine l p f s refl) (reflect l p a b)

-- Only an index binder belongs to the source header. Both slots move self.
data Slot : Set where index local : Slot

visible : Slot → Nat → Nat
visible index p = suc p
visible local p = p

near : Slot → Nat → Nat
near index l = l
near local l = suc l

offset : ∀ b l p → near b l + visible b p ≡ suc (l + p)
offset index l p = plusSuccessor l p
offset local l p = refl

next : ∀ b p → visible b (suc p) ≡ suc (visible b p)
next index p = refl
next local p = refl

target : ∀ b l p → ren (skip l) (var (l + p)) ≡ var (near b l + visible b p)
target b l p = cong var (move l p ∙ sym (offset b l p))

-- A lifted argument cannot refer to the new index, even at the first disagreement.
fixed-count : ∀ b l p xs →
              agreement (visible b p) (near b l) (mapList (ren (skip l)) xs) ≡ agreement p l xs
fixed-count local l zero xs = refl
fixed-count index l zero [] = refl
fixed-count index l zero (x ∷ xs) with termEq (ren (skip l) x) (var (l + 0))
... | no _ = refl
... | yes eq with varIndex {k = l} (x , eq)
...   | j , e = absurd (miss l j (e ∙ right l))
  where
    right : ∀ n → n + 0 ≡ n
    right zero = refl
    right (suc n) = cong suc (right n)
fixed-count index l (suc p) [] = refl
fixed-count local l (suc p) [] = refl
fixed-count b l (suc p) (x ∷ xs) rewrite next b p
  with termEq (ren (skip l) x) (var (near b l + visible b p)) | termEq x (var (l + p))
... | no _ | no _ = refl
... | no missing | yes refl = absurd (missing (target b l p))
... | yes e | no missing = absurd (missing (skip-injective l {x} {var (l + p)} (e ∙ sym (target b l p))))
... | yes _ | yes _ = cong suc (fixed-count b l p xs)

same-args : ∀ l {i j t u w} (s : Spine i w t) (r : Spine j w u) → ren (skip l) t ≡ u →
            ∀ xs → arguments r (mapList (ren (skip l)) xs) ≡ mapList (ren (skip l)) (arguments s xs)
same-args l head head _ xs = refl
same-args l (more {a = x} s _) (more r _) refl xs = same-args l s r refl (x ∷ xs)

same-count : ∀ b l p {i j t u w} (s : Spine i w t) (r : Spine j w u) → ren (skip l) t ≡ u →
             agreement (visible b p) (near b l) (arguments r []) ≡ agreement p l (arguments s [])
same-count b l p s r e rewrite same-args l s r e [] = fixed-count b l p (arguments s [])

up : ∀ l p {w t} → Admitted (l + p) w t → Admitted (suc (l + p)) w (ren (skip l) t)
up l p (ordinary e) = ordinary (keep l p e)
up l p (recursive (direct s)) = recursive (direct (lift-spine l p s))
up l p (recursive (under a c)) = combine (keep l p a) (up (suc l) p (recursive c))

codomain : ∀ {A B C D} → Pi A B ≡ Pi C D → B ≡ D
codomain refl = refl

down : ∀ l p {w t} x → Admitted (suc (l + p)) w t → ren (skip l) x ≡ t → Admitted (l + p) w x
down l p x (ordinary a) refl = ordinary (reflect l p x a)
down l p x (recursive (direct s)) e = recursive (direct (lower-spine l p x s e))
down l p (Pi A B) (recursive (under a c)) e =
  combine (reflect l p A (domain {i = suc (l + p)} e a)) (down (suc l) p B (recursive c) (codomain e))
  where
    domain : ∀ {A B C D i} → Pi A B ≡ Pi C D → Preimage i C → Preimage i A
    domain refl a = a

closer : ∀ b l → near b (suc l) ≡ suc (near b l)
closer index l = refl
closer local l = refl

same-prefix : ∀ b l p {i j h h′ w} (c : Child i w h) (d : Child j w h′) →
              ren (skip l) (signature h) ≡ signature h′ →
              prefix (visible b p) (near b l) d ≡ prefix p l c
same-prefix b l p (direct s) (direct r) e = same-count b l p s r e
same-prefix b l p (direct head) (under _ _) ()
same-prefix b l p (direct (more _ _)) (under _ _) ()
same-prefix b l p (under _ _) (direct head) ()
same-prefix b l p (under _ _) (direct (more _ _)) ()
same-prefix b l p (under _ c) (under _ d) e =
  cong (λ n → prefix (visible b p) n d) (sym (closer b l)) ∙ same-prefix b (suc l) p c d (codomain e)

cast : ∀ {A : Set} {i j : A} (P : A → Set) → i ≡ j → P i → P j
cast P refl x = x

same-result : ∀ b w p l t →
  atSelf w (visible b p) (near b l) (ren (skip l) t) ≡ atSelf w p l t
same-result b w p l t with spine (near b l + visible b p) w (ren (skip l) t) | spine (l + p) w t
... | no _ | no _ = refl
... | no bad | yes s =
  absurd (bad (cast (λ i → Spine i w (ren (skip l) t)) (sym (offset b l p)) (lift-spine l p s)))
... | yes r | no bad =
  absurd (bad (lower-spine l p t (cast (λ i → Spine i w (ren (skip l) t)) (offset b l p) r) refl))
... | yes r | yes s = cong just (same-count b l p s r refl)

-- A constructor result, unlike an ordinary field, always limits the prefix.
limit : ∀ p l xs → minimum p (agreement p l xs) ≡ agreement p l xs
limit zero l xs = refl
limit (suc p) l [] = refl
limit (suc p) l (x ∷ xs) with termEq x (var (l + p))
... | no _ = refl
... | yes _ = cong suc (limit p l xs)

cap : ∀ p x y → minimum p y ≡ y → minimum p (minimum x y) ≡ minimum x y
cap zero x zero _ with x
... | zero = refl
... | suc _ = refl
cap zero x (suc y) ()
cap (suc p) zero y e = refl
cap (suc p) (suc x) zero e = refl
cap (suc p) (suc x) (suc y) e = cong suc (cap p x y (ConstructorScope.suc-injective e))

bound : ∀ w p l n t → both (just p) (inspect w p l n t) ≡ inspect w p l n t
bound w p l zero t with spine (l + p) w t
... | no _ = refl
... | yes s = cong just (limit p l (arguments s []))
bound w p l (suc n) (Pi A B) with fieldPrefix w p l A | inspect w p (suc l) n B | bound w p (suc l) n B
... | nothing | _ | _ = refl
... | just x | nothing | _ = refl
... | just x | just y | e = cong just (cap p x y (unpack e))
  where
    unpack : ∀ {i j : Nat} → just i ≡ just j → i ≡ j
    unpack refl = refl
bound w p l (suc n) (var _) = refl
bound w p l (suc n) (node (universe _) _) = refl
bound w p l (suc n) (node (constant _) _) = refl
bound w p l (suc n) (node lam _) = refl
bound w p l (suc n) (node app _) = refl
bound w p l (suc n) (node def _) = refl

extra : ∀ p i → minimum (suc p) (minimum p i) ≡ minimum p i
extra zero i = refl
extra (suc p) zero = refl
extra (suc p) (suc i) = cong suc (extra p i)

neutral : ∀ b p r → both (just p) r ≡ r → both (just (visible b p)) r ≡ both (just p) r
neutral local p r _ = refl
neutral index p nothing e = refl
neutral index p (just i) e = cong (both (just (suc p))) (sym e) ∙ cong just (extra p i)

-- An ordinary field reports every visible binder. The remaining constructor
-- limits both answers to p, so only recursive fields can change the minimum.
same-field : ∀ b w p l t u r → ren (skip l) t ≡ u → both (just p) r ≡ r →
  both (fieldPrefix w (visible b p) (near b l) u) r ≡ both (fieldPrefix w p l t) r
same-field b w p l t u r e bound-r
  with classify (near b l + visible b p) w u | classify (l + p) w t
... | no _ | no _ = refl
... | no bad | yes a = absurd (bad (cast (λ i → Admitted i w u) (sym (offset b l p))
                                      (cast (Admitted (suc (l + p)) w) e (up l p a))))
... | yes d | no bad = absurd (bad (down l p t (cast (λ i → Admitted i w u) (offset b l p) d) e))
... | yes (ordinary _) | yes (ordinary _) = neutral b p r bound-r
... | yes (ordinary a) | yes (recursive c) =
  absurd (needs-self c (reflect l p _ (cast (Preimage (suc (l + p))) (sym e)
                                        (cast (λ i → Preimage i u) (offset b l p) a))))
... | yes (recursive c) | yes (ordinary a) =
  absurd (needs-self c (cast (λ i → Preimage i u) (sym (offset b l p))
                          (cast (Preimage (suc (l + p))) e (keep l p a))))
... | yes (recursive d) | yes (recursive c) = cong (λ n → both (just n) r) (same-prefix b l p c d e)

insert : ∀ b w p l n t →
  inspect w (visible b p) (near b l) n (ren (skip l) t) ≡ inspect w p l n t
insert b w p l zero t = same-result b w p l t
insert b w p l (suc n) (Pi A B)
  rewrite sym (closer b l) | insert b w p (suc l) n B =
  same-field b w p l A _ _ refl (bound w p (suc l) n B)
insert b w p l (suc n) (var _) = refl
insert b w p l (suc n) (node (universe _) _) = refl
insert b w p l (suc n) (node (constant _) _) = refl
insert b w p l (suc n) (node lam _) = refl
insert b w p l (suc n) (node app _) = refl
insert b w p l (suc n) (node def _) = refl

-- The terms must already agree up to insertion of the source index slots.
source : ∀ w p k n t → inspect w (k + p) 0 n (raiseBy k t) ≡ inspect w p 0 n t
source w p zero n t = refl
source w p (suc k) n t = insert index w (k + p) 0 n (raiseBy k t) ∙ source w p k n t

past : ∀ k t → ren (skip k) (raiseBy k t) ≡ raiseBy (suc k) t
past zero t = refl
past (suc k) t = renWeaken (skip k) (raiseBy k t) ∙ cong (ren suc) (past k t)

branch : ∀ w p k n t → inspect w p k n (raiseBy k t) ≡ inspect w p 0 n t
branch w p zero n t = refl
branch w p (suc k) n t = cong (inspect w p (suc k) n) (sym (past k t)) ∙
                           (insert local w p k n (raiseBy k t) ∙ branch w p k n t)

-- Lowering relates the actual input to the raised term used by the proof.
rebind : ∀ p k b n t u → lowered k t ≡ just u →
         inspect (k + p) (k + p) 0 n t ≡ inspect (k + p) p b n (raiseBy b u)
rebind p k b n t u with lower k t
... | no _ = λ ()
... | yes (x , refl) = λ { refl → source (k + p) p k n x ∙ sym (branch (k + p) p b n x) }

-- Compare independently completed normalizations in parameter extensions.
module Normalized where
  open import FunctionConversion using (One; Empty; Both) renaming (both to pair)
  open import FunctionNormalization using (NormalAt; Finished; finished; sameNormal)
  open NormalAt using (value; normalForm; agrees)
  open import FunctionTyping using (Context; param; env)
  open import LocalDefinitions using (In; expandShift; expand; assume; renameIn; unfold; pastVar; reverse; trans)
  open import FiniteTranslation using (subOne)

  data Extension (Γ : Context) : Nat → Context → Set where
    base : Extension Γ 0 Γ
    add : ∀ {k Δ A} → Extension Γ k Δ → Extension Γ (suc k) (param Δ A)

  shift-finished : ∀ {Γ t} → Finished Γ t → Finished (assume Γ) (ren suc t)
  shift-finished {Γ} {t} f =
    finished still (expandShift (expand Γ) (expand (assume Γ)) (λ _ → refl) t ∙
                    cong (ren suc) (Finished.expandedAlready f))
    where
      still : ∀ {u} → One (ren suc t) u → Empty
      still step with subOne (undo 0) step
      ... | p rewrite undo-term 0 t = Finished.normal f p

  shift : ∀ {Γ Δ k t u} → Extension Γ k Δ → Finished (env Γ) u → In (env Γ) t u →
          Both (Finished (env Δ) (raiseBy k u)) (In (env Δ) (raiseBy k t) (raiseBy k u))
  shift base f eq = pair f eq
  shift (add e) f eq with shift e f eq
  ... | pair g p = pair (shift-finished g) (renameIn suc (λ q → unfold (pastVar q)) p)

  agree : ∀ {Γ Δ k t A B} → Extension Γ k Δ → (a : NormalAt Γ t A) →
           (b : NormalAt Δ (raiseBy k t) B) → value b ≡ raiseBy k (value a)
  agree e a b with shift e (normalForm a) (agrees a)
  ... | pair f p = sameNormal (normalForm b) f (trans (reverse (agrees b)) p)

  compare : ∀ {Γ Δ Ξ k m t u A B C} p n → lowered k t ≡ just u →
            Extension Γ k Δ → Extension Γ m Ξ →
            NormalAt Γ u A → (a : NormalAt Δ t B) → (b : NormalAt Ξ (raiseBy m u) C) →
            inspect (k + p) (k + p) 0 n (value a) ≡ inspect (k + p) p m n (value b)
  compare {k = k} {m} {t} p n with lower k t
  ... | no _ = λ ()
  ... | yes (u , refl) = λ { refl x y z a b →
    cong (inspect (k + p) (k + p) 0 n) (agree x z a) ∙
      ((source (k + p) p k n (value z) ∙ sym (branch (k + p) p m n (value z))) ∙
       cong (inspect (k + p) p m n) (sym (agree y z b))) }

module Examples where
  -- In the context N, z, D, the stored N field imposes no restriction.
  -- The result D x supplies the bound in both contexts.
  stored = Pi (var 2) (App (var 1) (var 0))
  source-field : fieldPrefix 1 1 0 (var 3) ≡ just 1
  source-field = refl
  core-field : fieldPrefix 1 0 0 (var 2) ≡ just 0
  core-field = refl
  whole : inspect 1 1 0 1 (raiseBy 1 stored) ≡ just 0
  whole = refl
  inserted : inspect 1 1 0 1 (raiseBy 1 stored) ≡ inspect 1 0 2 1 (raiseBy 2 stored)
  inserted = rebind 0 1 2 1 (raiseBy 1 stored) stored refl

  -- D tag k under the callback binder retains tag across both moves.
  step = signature (RecordedParameters.step 1)
  callback : inspect 2 2 0 1 (raiseBy 1 step) ≡ inspect 2 1 2 1 (raiseBy 2 step)
  callback = rebind 1 1 2 1 (raiseBy 1 step) step refl

  -- Transfer retains tag and mark while dropping its two dependent indices.
  open ConstructorExport.Transfer using (fields)
  carry = signature (fields 5 (var 1))
  carry-prefix : inspect 4 4 0 3 carry ≡ just 2
  carry-prefix = refl
  carry-branch : inspect 4 4 0 3 carry ≡ inspect 4 2 2 3 carry
  carry-branch = rebind 2 2 2 3 carry _ refl

  still-free : lowered 1 (signature Signal.implicitAck) ≡ nothing
  still-free = refl

  -- Exposing the result D x takes one beta step. Only completed scans agree.
  open import FunctionConversion using (U)
  open import FunctionTyping using (param)
  open import FunctionBinders using (bind; result; subHeader)
  core = param Signal.inputs (signature Signal.h)
  withIndex = param core (var 2)
  delayed = bind (var 2) (result (App (Lam (U 0) (U 0) (var 0)) (App (var 1) (var 0))))
  lifted = subHeader (λ i → var (suc i)) delayed

  incomplete : one 0 0 withIndex 1 1 lifted ≡ unfinished
  incomplete = refl
  in-source : one 1 0 withIndex 1 1 lifted ≡ ready 0
  in-source = refl
  in-core : one 2 0 core 1 0 delayed ≡ ready 0
  in-core = refl
