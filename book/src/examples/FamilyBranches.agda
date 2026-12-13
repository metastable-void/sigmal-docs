{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module FamilyBranches where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Nat using (_+_)
open import FunctionTerms
open import FunctionTyping using (Context; param; Valid; param✓; Formed; atLevel; product; productParts;
                                 Renames; liftP; skipP; renameTyped)
open import LocalDefinitions using (pastVar; asRenaming)
open import FunctionConversion using (both)
open import FunctionBinders using (Header; signature; module AnonymousArrow)
open AnonymousArrow using (arrow)
open import FunctionChecking using (yes; no; incomplete; module Check)
open import ReplayBudget using (limited)
import IndexedChildren as H
open import RecordFieldComparison using (done; pending; invalid; andThen)
open import ConstructorBranches using (rigid; module Branch; module ResultType)
open import LocalUnfolding using (plusZero; plusSuccessor)
import FamilyConstructors as C
open C using (Prefix; suffix; retain; scope; indices; Result; ready; unfinished; unavailable; _>>=_)

-- Opening the prefix inserts only fresh parameters, even under outer definitions.
through : ∀ {p} (q : Prefix p) Γ k → rigid (p + k) (scope q Γ) ≡ rigid k Γ
through (suffix _) Γ k = refl
through {suc p} (retain A q) Γ k with through q (param Γ A) (suc k)
... | e rewrite plusSuccessor p k = e

fresh : ∀ {p} (q : Prefix p) Γ F → rigid (suc p) (scope q (param Γ F)) ≡ true
fresh {p} q Γ F with through q (param Γ F) 1
... | e rewrite plusSuccessor p 0 | plusZero p = e

-- Reserve each constructor's own slot. Its type sees only the common base.
up : Ren → Ren
up ρ i = suc (ρ i)

extend : Context → Ren → List Header → Context
extend Δ ρ [] = Δ
extend Δ ρ (c ∷ cs) = extend (param Δ (ren ρ (signature c))) (up ρ) cs

offset : List Header → Nat → Nat
offset [] i = i
offset (_ ∷ cs) i = offset cs (suc i)

past : List Header → Ren → Ren
past cs τ i = offset cs (τ i)

idR : Ren
idR i = i

id-ren : ∀ t → ren idR t ≡ t
id-ren t = sym (asRenaming idR t) ∙ subId var (λ _ → refl) t

identity : ∀ {Δ} → Renames Δ Δ idR
Renames.position identity {A = A} p rewrite id-ren A = p
Renames.body identity {v = v} p rewrite id-ren v = p

one : ∀ {Γ Δ ρ A} → Renames Γ Δ ρ → Renames Γ (param Δ A) (up ρ)
Renames.position (one {ρ = ρ} r) {A = A} p
  rewrite sym (renRen suc ρ (up ρ) (λ _ → refl) A) = skipP (Renames.position r p)
Renames.body (one {ρ = ρ} r) {v = v} p
  rewrite sym (renRen suc ρ (up ρ) (λ _ → refl) v) = pastVar (Renames.body r p)

many : ∀ {Γ Δ τ} cs ρ → Renames Γ Δ τ → Renames Γ (extend Δ ρ cs) (past cs τ)
many [] ρ r = r
many (_ ∷ cs) ρ r = many cs (up ρ) (one r)

-- One method per constructor, in the order supplied by the key checker.
module All (Γ : Context) (family : Header) {p} (q : Prefix p) (j : Nat) where
  base = scope q (param Γ (signature family))
  module B c = Branch base p (indices q) c j

  data Methods : List Header → Set where
    empty : Methods []
    add : ∀ {c cs} → B.Method c → Methods cs → Methods (c ∷ cs)

  types : ∀ {cs} → Methods cs → List Term
  types empty = []
  types (add {c} m ms) = B.Method.type c m ∷ types ms

  motive = H.motiveTy (indices q) (H.family p 0) j
  module R = ResultType p (indices q)

  -- Check the common context even when there are no methods.
  record Goal : Set where
    constructor goal
    field
      valid : Valid base
      motive-ok : Formed base motive
      result-ok : Formed (param base motive) R.body

  prepare : Nat → Result Goal
  prepare k with Check.validateContext (limited k) (param base (Pi motive R.body))
  ... | no _ = C.invalid
  ... | incomplete _ = unfinished
  ... | yes (param✓ g t) with productParts t
  ...   | both a b = ready (goal g a b)

  context-ok : ∀ {Δ ρ cs} → Methods cs → Valid Δ → Renames base Δ ρ → Valid (extend Δ ρ cs)
  context-ok empty g r = g
  context-ok (add {c} m ms) g r with B.Method.valid c m
  ... | param✓ (param✓ _ a) _ = context-ok ms (param✓ g (renameTyped r a)) (one r)

  -- The constructor stays under the later constructors. The motive is always newest.
  slot : List Header → Ren → Ren
  slot cs ρ = liftR inner (past cs (liftR inner ρ))

  common : Context → Ren → List Header → Context
  common Δ ρ cs = param (extend Δ ρ cs) (ren (past cs ρ) motive)

  focus : ∀ {Δ ρ} c cs → Renames base Δ ρ →
          Renames (B.Γ c) (common Δ ρ (c ∷ cs)) (slot cs ρ)
  focus {Δ} {ρ} c cs r with
    liftP (ren suc motive)
      (many {Δ = param Δ (ren ρ (signature c))} cs (up ρ) (liftP (signature c) r))
  ... | f rewrite renRen (past cs (liftR inner ρ)) suc (past cs (up ρ)) (λ _ → refl) motive = f

  arms : ∀ {cs} → Ren → Methods cs → Term → Term
  arms ρ empty T = T
  arms ρ (add {c} {cs} m ms) T =
    arrow (ren (slot cs ρ) (B.Method.type c m)) (arms (up ρ) ms T)

  arms-formed : ∀ {Δ ρ cs T} (ms : Methods cs) → Renames base Δ ρ →
                Formed (common Δ ρ cs) T → Formed (common Δ ρ cs) (arms ρ ms T)
  arms-formed empty r t = t
  arms-formed {Δ} {ρ} (add {c} {cs} m ms) r t = atLevel _
    (AnonymousArrow.formed
      (renameTyped (focus c cs r) (Formed.formation (B.Method.formed c m)))
      (Formed.formation (arms-formed {param Δ (ren ρ (signature c))} ms (one r) t)))

  eliminator : ∀ {cs} → Methods cs → Term
  eliminator {cs} ms = Pi (ren (past cs idR) motive)
    (arms idR ms (ren (liftR inner (past cs idR)) R.body))

  formed : ∀ {cs} (ms : Methods cs) → Goal → Formed (extend base idR cs) (eliminator ms)
  formed {cs} ms g =
    let r = many {Δ = base} cs idR identity
        t = atLevel _ (renameTyped (liftP motive r) (Formed.formation (Goal.result-ok g)))
    in atLevel _ (product (renameTyped r (Formed.formation (Goal.motive-ok g)))
       (Formed.formation (arms-formed {base} {idR} ms identity t)))

  check : ∀ k cs → Result (Methods cs)
  check k [] = ready empty
  check k (c ∷ cs) with andThen (B.prepare c k (fresh q Γ (signature family))) (B.assemble c k)
  ... | invalid = C.invalid
  ... | pending = unfinished
  ... | done m = check k cs >>= λ ms → ready (add m ms)

module Replay (fuel : Nat) (Γ : Context) (family : Header) (p : Nat) (ctors : List Header) (j : Nat) where
  record Checked : Set where
    constructor checked
    field
      layout : Prefix p
      accepted : C.openCore fuel Γ family p ctors ≡ ready layout
      target : All.Goal Γ family layout j
      methods : All.Methods Γ family layout j ctors

    module A = All Γ family layout j
    context = extend A.base idR ctors
    type = A.eliminator methods

    valid : Valid context
    valid = A.context-ok methods (A.Goal.valid target) identity

    formed : Formed context type
    formed = A.formed methods target

  check : Result Checked
  check with C.openCore fuel Γ family p ctors in eq
  ... | C.invalid = C.invalid
  ... | unavailable = unavailable
  ... | unfinished = unfinished
  ... | ready q =
    let module A = All Γ family q j
    in A.prepare fuel >>= λ g →
       A.check fuel ctors >>= λ ms → ready (checked q eq g ms)

  -- Each entry still has its own local constructor and motive.
  branch-types : Result (List Term)
  branch-types = check >>= λ a →
    ready (All.types Γ family (Checked.layout a) j (Checked.methods a))

  signature-type : Result Term
  signature-type = check >>= λ a → ready (Checked.type a)
