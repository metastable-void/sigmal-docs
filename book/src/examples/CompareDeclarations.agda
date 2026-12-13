{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module CompareDeclarations where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawTerms true
open import RawConversion true using (U; Both; both; miss; Empty; Absent)
open import RawDefinitions true using (Env; In; trans; reverse)
open import RawTyping true
open import RawChecking true using (yes; no; incomplete; module Requests; module Rules; module Persistence)
open Requests
open import LiteralInputs using (covers)
open import RecordChecking using (limited)
open import RecordBudget using (Halts; plans; questions)
open import ReplayBudget using (Eventually)
open Persistence using (Settled)
open import RecordCorrespondence using (Maps; At; includes)
open import ProjectionInference using (find)

Agree : Env → Term → Term → Set
Agree E R S = Both (Maps E R S) (Maps E S R)

-- Find the projection once per field. Equal key sets suffice to reverse
-- a completed map, since any two types of the same projection convert.
back : ∀ {Γ R S ks ls i j} → Row on Γ ks R i → Row on Γ ls S j → Covers ks ls →
       Maps (env Γ) R S → Maps (env Γ) S R
back {Γ} {R} {S} {ks} {ls} {i} {j} h g c p {k} f
  with find (var 0) k ks r (get′ r (variable′ hereP))
            (λ a → absentField s (get′ s (variable′ hereP)) f (c a))
  where
    r : Row on (param Γ R) ks (ren suc R) i
    r = renameRow weakenP h
    s : Row on (param Γ S) ls (ren suc S) j
    s = renameRow weakenP g
... | _ , q with p q
...   | _ , both t eq = _ , both q (trans (unique (typed f) (typed t)) (reverse eq))
  where
    typed : ∀ {A} → At S k A → param Γ S ⊢ Get on k (var 0) ∶ A
    typed = get′ (renameRow weakenP g) (variable′ hereP)

module Walk {Γ S ls j} (g : Valid (param Γ S)) (s : Row on (param Γ S) ls (ren suc S) j) where
  typed : ∀ {k B} → At S k B → param Γ S ⊢ Get on k (var 0) ∶ B
  typed = get′ s (variable′ hereP)

  Remaining : Term → Set
  Remaining D = ∀ {k A} → Field on (var 0) k D A →
                Σ Term (λ B → Both (At S k B) (In (env (param Γ S)) A B))

  scan : ∀ {D ks i} → Row on (param Γ S) ks D i → Covers ls ks → Plan (Remaining D)
  scan emptyRow c = prove (λ ())
  scan (column {k} {ks} {A = A} {B = D} _ a d) c
    with find (var 0) k ls s typed (λ n → reject (c n))
    where
      reject : ∀ {ks} → Absent k (k ∷ ks) → Empty
      reject (miss n _) = n refl
  ... | B , b = ask (compareTypes g (atLevel _ a) (typeFormed g (typed b))) continue necessary
    where
      necessary : Remaining (RCons on k A D) → In (env (param Γ S)) A B
      necessary p with p head
      ... | _ , both t eq = trans eq (unique (typed t) (typed b))

      rest : ∀ {i} → Absent i ls → Absent i ks
      rest n with c n
      ... | miss _ m = m

      continue : In (env (param Γ S)) A B → Plan (Remaining (RCons on k A D))
      continue eq = require (scan (subRow (argument (convert (typed b) a (reverse eq))) d) rest)
        (λ p f → p (next f)) λ p → prove λ { head → B , both b eq ; (next f) → p f }

compare : ∀ {Γ R S ks ls i j} → Valid Γ → Row on Γ ks R i → Row on Γ ls S j →
          Plan (Agree (env Γ) R S)
compare {ks = ks} {ls} g h d with covers ls ks
... | no n = refute (λ { (both p _) → n (includes h d p) })
... | yes c with covers ks ls
...   | no n = refute (λ { (both _ q) → n (includes d h q) })
...   | yes u = require (Walk.scan (param✓ g (table′ d)) (renameRow weakenP d) (renameRow weakenP h) c)
  (λ { (both p _) → p }) λ p → prove (both p (back h d u p))

settles : Halts → ∀ {Γ R S ks ls i j} (g : Valid Γ) (h : Row on Γ ks R i) (d : Row on Γ ls S j) →
          Eventually (λ b → Settled (run (limited b) (compare g h d)))
settles halts g h d = plans (questions halts) (compare g h d)

data Verdict : Set where same different invalid pending : Verdict

test : Nat → Context → Term → Term → Verdict
test b Γ R S with run (limited b) (Rules.validateContext Γ)
... | incomplete _ = pending
... | no _ = invalid
... | yes g with run (limited b) (Rules.row on g R)
...   | incomplete _ = pending
...   | no _ = invalid
...   | yes (_ , h) with run (limited b) (Rules.row on g S)
...     | incomplete _ = pending
...     | no _ = invalid
...     | yes (_ , d) with run (limited b) (compare g h d)
...       | incomplete _ = pending
...       | no _ = different
...       | yes _ = same

module Cases where
  -- A : U 0, F : A → U 0, keep : A → U 0 := λ x. A
  A = param nil (U 0)
  F = param A (Pi (var 0) (U 0))
  Γ = local F (Pi (var 1) (U 0)) (Lam (var 1) (U 0) (var 2))
  row : Nat → Nat → Term → Term
  row k j f = RCons on k (var 2) (RCons on j (App f (var 0)) (RNil on))
  left = row 0 1 (var 1)
  right = row 1 0 (var 1)

  insufficient : test 0 Γ left right ≡ pending
  insufficient = refl
  erased : test 1 Γ left right ≡ same
  erased = refl
  neutral-family : test 1 Γ (row 0 1 (var 2)) (row 1 0 (var 2)) ≡ different
  neutral-family = refl
  keys-first : test 0 Γ left (RCons on 0 (var 2) (RNil on)) ≡ different
  keys-first = refl
  duplicate : test 0 Γ (row 1 1 (var 1)) right ≡ invalid
  duplicate = refl

  -- The field after X and Y has type X → Y, in both orders.
  types : Nat → Nat → Term → Term
  types k j T = RCons on k (U 0) (RCons on j (U 0) (RCons on 2 T (RNil on)))
  original = types 0 1 (Pi (var 1) (var 1))
  swapped = types 1 0 (Pi (var 0) (var 2))
  wrong = types 1 0 (Pi (var 1) (var 1))
  under-binder : test 0 nil original swapped ≡ same
  under-binder = refl
  reversed-arrow : test 0 nil original wrong ≡ different
  reversed-arrow = refl
  shorter = RCons on 0 (U 0) (RCons on 1 (U 0) (RNil on))
  surplus : test 0 nil original shorter ≡ different
  surplus = refl
  missing : test 0 nil shorter original ≡ different
  missing = refl

  -- Before the type field, index zero names the outer type. After it,
  -- that same index names the field and the outer type has moved to one.
  beforeField = RCons on 1 (var 0) (RCons on 0 (U 0) (RNil on))
  afterField = RCons on 0 (U 0) (RCons on 1 (var 0) (RNil on))
  shifted = RCons on 0 (U 0) (RCons on 1 (var 1) (RNil on))
  shadowed : test 0 A beforeField afterField ≡ different
  shadowed = refl
  outer-preserved : test 0 A beforeField shifted ≡ same
  outer-preserved = refl

  -- A nested record projects a type through an earlier package.
  package = RCons on 0 (U 0) (RNil on)
  nested = RCons on 0 package (RCons on 1 (Get on 0 (var 0)) (RCons on 2 (U 0) (RNil on)))
  moved = RCons on 2 (U 0) (RCons on 0 package (RCons on 1 (Get on 0 (var 0)) (RNil on)))
  captured = RCons on 2 (U 0) (RCons on 0 package (RCons on 1 (var 1) (RNil on)))
  nested-projection : test 0 nil nested moved ≡ same
  nested-projection = refl
  changed-dependency : test 0 nil nested captured ≡ different
  changed-dependency = refl

  -- A discarded argument must still check at the declared domain.
  bad = RCons on 0 (var 2) (RCons on 1 (App (var 1) (U 0)) (RNil on))
  erased-error : test 1 Γ left bad ≡ invalid
  erased-error = refl
  blank : test 0 nil (RNil on) (RNil on) ≡ same
  blank = refl

  -- Distinct parameters may receive the same argument.
  parameters = param A (U 0)
  first = RCons on 0 (var 1) (RNil on)
  second = RCons on 0 (var 0) (RNil on)
  distinct : test 0 parameters first second ≡ different
  distinct = refl
  specialized : test 0 A (first [ var 0 ]) (second [ var 0 ]) ≡ same
  specialized = refl
