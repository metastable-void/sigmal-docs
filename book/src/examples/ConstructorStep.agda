{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ConstructorStep where

open import Agda.Builtin.Nat using (_+_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_; snd)
open import FunctionTerms
open import FunctionBinders using (Header)
open import FunctionChecking using (Decide; yes; no; module Rules; module ReplayEvidence;
                                    module Requests; module Conversion)
open import FunctionNormalization using (natEq; absurd)
open import FunctionTyping using (Context; Valid; env; _⊢_∶_; convert; Formed; typeFormed)
open import FunctionConversion using (Both; both; Empty)
open import LocalDefinitions using (In)
open import ReplayBudget using (limited)
open import RecordFieldComparison using (decision)
open import ConstructorExport using (arity)
open import ConstructorBranches using (outside)
open import FamilyConstructors using (Result; ready; invalid; _>>=_; mapList)
import InterfaceSubstitution as I
import IndexedChildren as H
import KeyedElimination as E
import ConstructorSlots

module Using {S : Set} (sameSite : (x y : S) → Decide (x ≡ y)) where
  open E.Using sameSite
  open D using (Named; keyed)
  open D.Using (λ x y → K.answer (K.equal x y)) using (length; headers)
  open ConstructorSlots.Using sameSite using (At; head; later; module Actual;
    Built; done; add; Absent; away; absent; newest; module Evidence)

  -- The scrutinee determines the slot. No separate key comes from the caller.
  record View (n : Nat) (cs : List (Named Header)) (v : Term) : Set where
    pattern
    constructor hit
    field
      {k} : Key
      {c} : Header
      {i} : Nat
      position : At k c cs i
      args : List Term
      spine : H.apps (var (n + i)) args ≡ v

  seek : ∀ n cs x xs → Maybe (View n cs (H.apps (var x) xs))
  seek n [] x xs = nothing
  seek n (keyed _ _ ∷ cs) x xs with natEq (n + length cs) x
  ... | yes refl = just (hit head xs refl)
  ... | no _ with seek n cs x xs
  ...   | nothing = nothing
  ...   | just (hit p ys eq) = just (hit (later p) ys eq)

  view : ∀ n cs v xs → Maybe (View n cs (H.apps v xs))
  view n cs (var x) xs = seek n cs x xs
  view n cs (App f x) xs = view n cs f (x ∷ xs)
  view _ _ _ _ = nothing

  private
    gather : ∀ n cs t xs → view n cs (H.apps t xs) [] ≡ view n cs t xs
    gather n cs t [] = refl
    gather n cs t (x ∷ xs) = gather n cs (App t x) xs

    found : ∀ {k c cs i} → At k c cs i → ∀ n x xs → n + i ≡ x →
            seek n cs x xs ≡ nothing → Empty
    found (head {cs}) n x xs e bad with natEq (n + length cs) x
    found head n ._ xs e () | yes refl
    ... | no neq = neq e
    found (later {keyed _ _} {cs} pos) n x xs e bad with natEq (n + length cs) x
    found (later {keyed _ _} pos) n ._ xs e () | yes refl
    ... | no _ with seek n cs x xs in eq
    ...   | nothing = found pos n x xs e eq
    found (later {keyed _ _} pos) n x xs e () | no _ | just (hit _ _ _)

  -- Lookup cannot miss a constructor under any number of client binders.
  visible : ∀ {k c cs i} → At k c cs i → ∀ n xs →
            view n cs (H.apps (var (n + i)) xs) [] ≡ nothing → Empty
  visible {cs = cs} {i} p n xs miss = found p n _ xs refl (sym (gather n cs (var (n + i)) xs) ∙ miss)

  arm : ∀ {k c cs i bs} → At k c cs i → Ordered cs bs → Term
  arm head (next {t = t} _ _) = t
  arm (later p) (next _ o) = arm p o

  restore : ∀ {x xs ys} → Remove x xs ys → Order (x ∷ ys) xs
  restore first = same
  restore (skip p) = followedBy swap (under (restore p))

  -- The selected term was supplied under this very key, even in an unordered list.
  supplied : ∀ {k c cs i bs} (p : At k c cs i) (o : Ordered cs bs) →
             Σ (List (Named Term)) (Remove (keyed k (arm p o)) bs)
  supplied head (next r _) = _ , r
  supplied (later p) (next r o) with supplied p o
  ... | _ , q with move-entry (restore r) (skip q)
  ...   | _ , hit′ , _ = _ , hit′

  private
    front : ∀ {x xs ys} → Remove x xs ys → Order xs (x ∷ ys)
    front first = same
    front (skip p) = followedBy (under (front p)) swap

    conflict : ∀ {k t xs ys} → Absent k xs → Remove (keyed k t) xs ys → Empty
    conflict (away neq _) first = neq refl
    conflict (away _ a) (skip r) = conflict a r

  -- Move both proposed entries past the same removals. Once a key is
  -- selected, the remaining branches cannot contain it again.
  unique : ∀ {cs ts acc out k j t u bs xs ys} → Built cs ts acc out → Ordered cs bs →
           Remove (keyed k t) bs xs → Remove (keyed j u) bs ys → k ≡ j → t ≡ u
  unique done none () _ _
  unique (add fresh b) (next r o) p q e with move-entry (front r) p | move-entry (front r) q
  ... | _ , first , _ | _ , first , _ = refl
  ... | _ , first , _ | _ , skip v , _ rewrite e = absurd (conflict (absent b (newest _ _ _) o) v)
  ... | _ , skip v , _ | _ , first , _ rewrite e = absurd (conflict (absent b (newest _ _ _) o) v)
  ... | _ , skip u , _ | _ , skip v , _ = unique b o u v e

  replay : ∀ {Θ} → Nat → Valid Θ → ∀ T t → Result (Θ ⊢ t ∶ T)
  replay k g T t = E.fromAttempt (decision (Requests.run (limited k) (Rules.replayIn g T t)))
                    >>= λ i → ready (ReplayEvidence.Interface.resultTerm i)

  module Run (fuel : Nat) (Γ : Context) (h : Header) (p : Nat) (cs : List (Named Header))
             (j : Nat) (locals ps : List Term) (M : Term) (ix : List Term) (v : Term) where
    open Replay fuel Γ h p cs j
    open Client locals ps
    open Call M ix v

    module Checked {bs} (a : Application bs) where
      open Application a
      open Instance client using (source; family; context; well-formed)
      module A = R.Checked.A source

      method : ∀ {k c ds i} → At k c ds i → A.Methods (headers ds) → A.B.Method c
      method head (A.add m _) = m
      method (later {keyed _ _} q) (A.add _ ms) = method q ms

      ts = arguments order
      r = recursor ts

      module Selected (d : View (length locals) cs v) where
        open View d
        module F = A.B c
        m = method position (R.Checked.methods source)
        module P = F.Method m
        b = ren suc (arm position order)
        xs = E.prepend (H.drop p args) (M ∷ Instance.σ client i ∷ Family.baseImages family locals ps)
        images = mapList (ren suc) xs
        σ = I.images images

        lhs = P.at-parent σ r
        rhs = P.right σ r b

        record Step : Set where
          constructor reduced
          branch-key = supplied position order
          only-arm : ∀ {t ys} → Remove (keyed k t) bs ys → arm position order ≡ t
          only-arm q = unique (Evidence.collection family) order (snd branch-key) q refl
          slot = Actual.at-slot client position
          field
            count-ok : length args ≡ p + arity c
            original : In (env context) lhs (term ts)
            result : context ⊢ rhs ∶ target

        open ReplayEvidence.Interface typed using (resultTerm; resultType)
        module V = I.Verify fuel well-formed

        -- The client's indices and parameters may agree only by conversion.
        finish : length args ≡ p + arity c →
                 Both (context ⊢ lhs ∶ P.target σ) (context ⊢ rhs ∶ P.target σ) → Result Step
        finish eq (both l t) =
          let g = Formed.formation resultType
          in E.fromAttempt (decision (Conversion.compare (limited fuel) well-formed
               (typeFormed well-formed l) resultType)) >>= λ same-type →
             E.fromAttempt (V.sameTerm (convert l g same-type) resultTerm) >>= λ original →
             ready (reduced eq original (convert t g same-type))

        -- Recheck the two inputs to the branch proof in the caller's extended scope.
        compute : Result Step
        compute with natEq (length args) (p + arity c)
        ... | no _ = invalid
        ... | yes eq =
          E.fromAttempt (V.check P.scope images) >>= λ a′ →
          replay fuel well-formed (sub σ F.R) r >>= λ rec →
          replay fuel well-formed (sub (outside F.h σ) P.type) b >>= λ branch →
          finish eq (P.step {σ = σ} a′ well-formed rec branch)

      advance : Result (Maybe (Σ (View (length locals) cs v) Selected.Step))
      advance with view (length locals) cs v []
      ... | nothing = ready nothing
      ... | just d = Selected.compute d >>= λ s → ready (just (d , s))

    run : List (Named Term) → Result (Maybe Term)
    run bs = check bs >>= λ a → Checked.advance a >>= λ where
      nothing → ready nothing
      (just (d , _)) → ready (just (Checked.Selected.rhs a d))
