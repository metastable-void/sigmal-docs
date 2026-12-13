{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module KeyedElimination where

open import Agda.Builtin.Nat using (_+_; _==_)
open import Agda.Builtin.Bool using (true; false)
open import Agda.Builtin.Maybe using (just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import FunctionChecking using (Decide; yes; no; module Check; module ReplayEvidence; module Rules; module Requests)
open import FunctionTerms
open import FunctionConversion using (Both; both)
open import FunctionTyping using (Context; param; Valid; Assigns; substitute; Formed; param✓)
open import FunctionNormalization using (natEq)
open import ReplayBudget using (limited)
import InterfaceSubstitution as I
import RecordFieldComparison as A
open import ClosedSymbols using (module Compare) renaming (Key to Symbol)
import EntryOrder
open import FunctionBinders using (Header; signature)
open import FamilyComparison using (module Declarations)
open import FamilyConstructors using (Result; ready; invalid; unfinished; unavailable; _>>=_)
import FamilyConstructors as C
import FamilyBranches as B
import IndexedChildren as H
import ConstructorExport as E

fromAttempt : ∀ {X} → A.Attempt X → Result X
fromAttempt (A.done x) = ready x
fromAttempt A.pending = unfinished
fromAttempt A.invalid = invalid

extend : Context → List Term → Context
extend Γ [] = Γ
extend Γ (t ∷ rest) = extend (param Γ t) rest

-- Telescope arguments arrive oldest first. A substitution starts at slot zero.
prepend : List Term → List Term → List Term
prepend [] tail = tail
prepend (x ∷ xs) tail = prepend xs (x ∷ tail)

-- Use the same equality on resolved keys for the declaration and the branches.
module Using {S : Set} (sameSite : (x y : S) → Decide (x ≡ y)) where
  Key = Symbol S
  module K = Compare sameSite
  module D = Declarations Key
  open D using (Named; keyed)
  open D.Using (λ x y → K.answer (K.equal x y)) using (find; length; headers; coreTable; bindConstructors; outerImages)

  open EntryOrder (Named Term) public

  extract : ∀ k xs → Result (Σ Term (λ t → Σ (List (Named Term)) (Remove (keyed k t) xs)))
  extract k [] = invalid
  extract k (keyed j v ∷ xs) with K.equal k j
  ... | yes refl = ready (v , xs , first)
  ... | no _ = extract k xs >>= λ { (t , ys , p) → ready (t , keyed j v ∷ ys , skip p) }

  -- Consume one branch for every constructor. All terms stay in the client context.
  data Ordered : List (Named Header) → List (Named Term) → Set where
    none : Ordered [] []
    next : ∀ {k h t cs xs ys} → Remove (keyed k t) xs ys →
           Ordered cs ys → Ordered (keyed k h ∷ cs) xs

  align : ∀ cs xs → Result (Ordered cs xs)
  align [] [] = ready none
  align [] (_ ∷ _) = invalid
  align (keyed k _ ∷ cs) xs = extract k xs >>= λ { (_ , ys , p) →
    align cs ys >>= λ tail → ready (next p tail) }

  arguments : ∀ {cs xs} → Ordered cs xs → List Term
  arguments none = []
  arguments (next {t = t} _ rest) = t ∷ arguments rest

  reorder : ∀ {cs xs ys} (a : Ordered cs xs) → Order xs ys →
            Σ (Ordered cs ys) (λ b → arguments a ≡ arguments b)
  reorder none q with empty-stays q
  ... | refl = none , refl
  reorder (next {t = t} p a) q with move-entry q p
  ... | _ , r , s with reorder a s
  ...   | b , eq = next r b , cong (t ∷_) eq

  -- The table stores callable types nearest first. Locate each constructor by
  -- its key, apply the parameters, and place it at its slot in the proof.
  references : List (Named Header) → List (Named Term) → Nat → List Term → List Term →
               Result (List Term)
  references [] _ _ _ tail = ready tail
  references (keyed k _ ∷ cs) table offset ps tail with find k table 0
  ... | nothing = invalid
  ... | just (i , _) = references cs table offset ps (H.apps (var (offset + i)) ps ∷ tail)

  module Replay (fuel : Nat) (Γ : Context) (h : Header) (p : Nat) (cs : List (Named Header))
                (j : Nat) where
    module R = B.Replay fuel Γ h p (headers cs) j
    open R using (Checked)

    exports : C.Prefix p → Result D.Interface
    exports q = coreTable h cs (C.callables q (headers cs))

    entries : D.Interface → List (Named Term)
    entries (D.checked _ _ ts) = ts

    record Family : Set where
      constructor paired
      field
        proof : Checked
        interface : D.Interface
        keys : exports (Checked.layout proof) ≡ ready interface

      table = entries interface
      self = param Γ (signature h)
      client = bindConstructors self table

      baseImages : List Term → List Term → List Term
      baseImages locals ps = prepend ps (outerImages self (length locals + length table))

      mapping : List Term → List Term → Result (List Term)
      mapping locals ps = references cs table (length locals) ps (baseImages locals ps)

    same-layout : ∀ {q r : C.Prefix p} → ready q ≡ ready r → q ≡ r
    same-layout refl = refl

    prepare : Result Family
    prepare = C.withReady (C.openCore fuel Γ h p (headers cs)) λ q eq →
      C.withReady (exports q) λ i keys →
      R.finish q eq >>= λ d →
      ready (paired d i (cong exports (same-layout (sym (Checked.accepted d) ∙ eq)) ∙ keys))

    module Client (locals ps : List Term) where
      record Instance : Set where
        constructor instance′
        field
          family : Family
          values : List Term
          resolved : Family.mapping family locals ps ≡ ready values
        Δ = extend (Family.client family) locals
        source = Family.proof family
        σ = I.images values
        type = sub σ (Checked.type source)
        field
          valid : Valid Δ
          applied : Assigns (Checked.context source) Δ σ

        -- The client cannot refer to the eliminator while defining its own inputs.
        context = param Δ type
        well-formed : Valid context
        well-formed = param✓ valid (substitute applied (Formed.formation (Checked.formed source)))

      instantiate : Family → Result Instance
      instantiate f with length ps == p
      ... | false = invalid
      ... | true = C.withReady (Family.mapping f locals ps) λ xs eq →
        fromAttempt (A.decision (Check.validateContext (limited fuel) (extend (Family.client f) locals))) >>= λ g →
        fromAttempt (I.Verify.check fuel g (Checked.valid (Family.proof f)) xs) >>= λ a →
        ready (instance′ f xs eq g a)

      module Call (M : Term) (ix : List Term) (v : Term) where
        target = ren suc (App (H.apps M ix) v)
        -- Weaken the caller's terms once, reserving slot zero for the eliminator.
        supply : Term → List Term → Term
        supply t xs = H.apps t (C.mapList (ren suc) xs)
        recursor : List Term → Term
        recursor bs = supply (App (var 0) (ren suc M)) bs
        term : List Term → Term
        term bs = App (supply (recursor bs) ix) (ren suc v)

        record Application (branches : List (Named Term)) : Set where
          constructor application
          field
            client : Instance
            count : length ix ≡ E.arity (C.indices (Checked.layout (Instance.source client)))
            order : Ordered cs branches
            typed : ReplayEvidence.Interface (Instance.context client) target (term (arguments order))

        inspect : ∀ (a : Instance) ts →
          Result (Both (length ix ≡ E.arity (C.indices (Checked.layout (Instance.source a))))
            (ReplayEvidence.Interface (Instance.context a) target (term ts)))
        inspect a ts with natEq (length ix) (E.arity (C.indices (Checked.layout (Instance.source a))))
        ... | no _ = invalid
        ... | yes eq =
          let plan = Rules.replayIn (Instance.well-formed a) target (term ts)
          in fromAttempt (A.decision (Requests.run (limited fuel) plan)) >>= λ t → ready (both eq t)

        verify : ∀ {branches} → Ordered cs branches → Instance → Result (Application branches)
        verify o a = inspect a (arguments o) >>= λ { (both n t) → ready (application a n o t) }

        check : ∀ branches → Result (Application branches)
        check branches = prepare >>= λ f → align cs branches >>= λ o → instantiate f >>= verify o
