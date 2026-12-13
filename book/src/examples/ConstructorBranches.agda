{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ConstructorBranches where

open import Agda.Builtin.Nat using (_+_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Sigma using (_,_)
open import FunctionTerms
open import FunctionConversion using (Both; both; Empty)
open import FunctionTyping using (Context; nil; param; local; env; Valid; param✓; _⊢_∶_; Formed; atLevel;
                                 typeFormed; apply′; variable′; hereP; product; productParts;
                                 Assigns; substitute; convert; unique)
open import FunctionBinders using (Header; bind; result; signature; bodyContext; bodyType;
                                   subHeader; module AnonymousArrow)
open import FunctionChildren using (inside; call; call-typed)
open import ConstructorScope using (Preimage)
open import ConstructorExport using (arity)
open import LocalDefinitions using (dropRaised)
open import FunctionChecking using (yes; no; lookup; module ReplayEvidence; module Rules)
open ReplayEvidence using (checked)
open import FunctionNormalization using (module WithBudget; complete; exhausted; answer; natEq;
                                         Finished; sameNormal)
open import RecordFieldComparison using (Attempt; done; invalid; pending; andThen; decision)
import FamilyConstructors as C
import IndexedChildren as H
module Arrow = AnonymousArrow

-- The branch binds the same fields as the constructor. Only the conclusion changes.
close : Header → Term → Term
close (result _) T = T
close (bind A h) T = Pi A (close h T)

close-formed : ∀ {Γ c T} h → Valid Γ → Γ ⊢ c ∶ signature h →
               Formed (bodyContext Γ h) T → Formed Γ (close h T)
close-formed (result _) g v t = t
close-formed (bind A h) g v t with productParts (Formed.formation (typeFormed g v))
... | both (atLevel _ a) _ =
  atLevel _ (product a (Formed.formation (close-formed h (param✓ g a) (call-typed v) t)))

-- The actual fields and all surrounding dependencies have a single typed assignment.
outside : Header → Sub → Sub
outside (result _) σ = σ
outside (bind _ h) σ i = outside h σ (suc i)

outer-term : ∀ h σ t → sub σ (inside h t) ≡ sub (outside h σ) t
outer-term (result _) σ t = refl
outer-term (bind A h) σ t = outer-term h σ (ren suc t) ∙
  subRen (outside h σ) suc (outside (bind A h) σ) (λ _ → refl) t

field-value : ∀ {Γ Δ σ A} h → Assigns (bodyContext (param Γ A) h) Δ σ →
              Δ ⊢ outside h σ 0 ∶ sub (λ i → outside h σ (suc i)) A
field-value {σ = σ} {A} h a with substitute a (H.weaken h (variable′ hereP))
... | q rewrite outer-term h σ (var 0) | outer-term h σ (ren suc A)
              | subRen (outside h σ) suc (λ i → outside h σ (suc i)) (λ _ → refl) A = q

instantiate : ∀ σ B → sub (liftS inner (λ i → σ (suc i))) B [ σ 0 ] ≡ sub σ B
instantiate σ = subSub (single (σ 0)) (liftS inner (λ i → σ (suc i))) σ law
  where
    law : ∀ i → sub (single (σ 0)) (liftS inner (λ j → σ (suc j)) i) ≡ σ i
    law zero = refl
    law (suc i) = dropRaised (σ 0) (σ (suc i))

feed : Header → Sub → Term → Term
feed (result _) σ b = b
feed (bind _ h) σ b = feed h σ (App b (outside h σ 0))

feed-typed : ∀ {Γ Δ σ b} h T → Assigns (bodyContext Γ h) Δ σ →
             Δ ⊢ b ∶ sub (outside h σ) (close h T) →
             Δ ⊢ feed h σ b ∶ sub σ T
feed-typed (result _) T a b = b
feed-typed {Γ} {σ = σ} (bind A h) T a b with apply′ b (field-value {Γ} {A = A} h a)
... | q rewrite instantiate (outside h σ) (close h T) = feed-typed {param Γ A} h T a q

-- Applying the constructor and applying the branch use the same field values.
applied-sub : ∀ h σ c → sub σ (H.saturated h c) ≡ feed h σ (sub (outside h σ) c)
applied-sub (result _) σ c = refl
applied-sub (bind A h) σ c rewrite applied-sub h σ (call c)
  | subRen (outside h σ) suc (outside (bind A h) σ) (λ _ → refl) c = refl

module Scan (Γ : Context) (p l : Nat) (ix : Header) where
  T = H.family p l
  self = l + p

  -- An occurrence records the selected term and its normalized type.
  record Occurrence (f : Term) (h : Header) : Set where
    constructor hit
    field
      shape : C.Child self (p + arity ix) h
      fixed : C.prefix p l shape ≡ p
      typed : Γ ⊢ f ∶ signature h
      normal : Finished (env Γ) (signature h)
    indices = H.indices p shape
    count = sym (H.length-indices p (arity ix) shape)
    endpoint = H.endpoint p (arity ix) l shape fixed
    goal : Term → Term
    goal M = H.hypType h indices M f
    code : Term → Sub → Term → Term
    code M σ = H.supply σ h indices M f
  open Occurrence

  data Selection (f : Term) : Set where
    ordinary : ∀ {F} → Preimage self F → Γ ⊢ f ∶ F → Finished (env Γ) F → Selection f
    recursive : ∀ {h} → Occurrence f h → Selection f

  -- Even a separately supplied witness cannot give a recursive field an ordinary type.
  exclusive : ∀ {f F h} → Preimage self F → Γ ⊢ f ∶ F → Finished (env Γ) F → Occurrence f h → Empty
  exclusive a v nf o with sameNormal nf (normal o) (unique v (typed o))
  ... | refl = C.needs-self (shape o) a

  -- The oldest field is at slot n-1. Even ordinary fields occupy a slot.
  data Row : Nat → Set where
    empty : Row 0
    take : ∀ {i} → Selection (var i) → Row i → Row (suc i)

  inspect : ∀ {f F} → Nat → Valid Γ → Γ ⊢ f ∶ F → Attempt (Selection f)
  inspect k g v with WithBudget.service k g (typeFormed g v)
  ... | exhausted _ = pending
  ... | complete (answer F sort nf eq) with C.classify self (p + arity ix) F
  ...   | no _ = invalid
  ...   | yes (C.ordinary a) = done (ordinary a (convert v sort eq) nf)
  ...   | yes (C.recursive c) with natEq (C.prefix p l c) p
  ...     | no _ = invalid
  ...     | yes same = done (recursive (hit c same (convert v sort eq) nf))

  collect : Nat → Valid Γ → (n : Nat) → Attempt (Row n)
  collect k g zero = done empty
  collect k g (suc i) with lookup Γ i
  ... | no _ = invalid
  ... | yes (_ , v) = andThen (inspect k g (variable′ v)) λ s →
                     andThen (collect k g i) λ rest → done (take s rest)

  arrows : ∀ {n} → Term → Row n → Term → Term
  arrows M empty P = P
  arrows M (take (ordinary _ _ _) hs) P = arrows M hs P
  arrows M (take (recursive h) hs) P = Arrow.arrow (goal h M) (arrows M hs P)

  pass : ∀ {n} → Term → Row n → Sub → Term → Term → Term
  pass M empty σ r b = b
  pass M (take (ordinary _ _ _) hs) σ r b = pass M hs σ r b
  pass M (take (recursive h) hs) σ r b = pass M hs σ r (App b (code h M σ r))

  module Checked {M j} (g : Valid Γ) (t : Γ ⊢ T ∶ signature ix)
                 (m : Γ ⊢ M ∶ H.motiveTy ix T j) where
    formed : ∀ {f h} (o : Occurrence f h) → Formed Γ (goal o M)
    formed {h = h} o =
      H.Generate.formed h ix (indices o) g (typed o) t (count o) (endpoint o) {j = j} m

    arrows-formed : ∀ {n P} (hs : Row n) → Formed Γ P → Formed Γ (arrows M hs P)
    arrows-formed empty q = q
    arrows-formed (take (ordinary _ _ _) hs) q = arrows-formed hs q
    arrows-formed (take (recursive h) hs) q = atLevel _
      (Arrow.formed (Formed.formation (formed h)) (Formed.formation (arrows-formed hs q)))

    give : ∀ {Δ σ r f h} (o : Occurrence f h) → Assigns Γ Δ σ → Valid Δ →
           Δ ⊢ r ∶ sub σ (H.recTy ix T M) → Δ ⊢ code o M σ r ∶ sub σ (goal o M)
    give {h = h} o a d r =
      H.supply-typed {M = M} h ix (indices o) a d (typed o) t (count o) (endpoint o) r

    pass-typed : ∀ {n Δ σ r b} (hs : Row n) P → Assigns Γ Δ σ → Valid Δ →
                 Δ ⊢ r ∶ sub σ (H.recTy ix T M) → Δ ⊢ b ∶ sub σ (arrows M hs P) →
                 Δ ⊢ pass M hs σ r b ∶ sub σ P
    pass-typed empty P a d r b = b
    pass-typed (take (ordinary _ _ _) hs) P a d r b = pass-typed hs P a d r b
    pass-typed {σ = σ} (take (recursive o) hs) P a d r b
      rewrite Arrow.specializes σ (goal o M) (arrows M hs P) =
      pass-typed hs P a d r (Arrow.applyArrow b (give o a d r))

-- Only the family and its fixed arguments have to be rigid.
rigid : Nat → Context → Bool
rigid zero _ = true
rigid (suc n) (param Γ _) = rigid n Γ
rigid (suc _) nil = false
rigid (suc _) (local _ _ _) = false

-- Both uses of the result telescope start at the same type under the motive.
module ResultType (p : Nat) (indices : Header) where
  raise : Nat → Sub
  raise l i = var (l + i)

  body = H.recTy (subHeader (raise 1) indices) (H.family p 1) (var 0)

  private
    compose : ∀ σ τ υ → (∀ i → sub σ (τ i) ≡ υ i) → ∀ h →
              subHeader σ (subHeader τ h) ≡ subHeader υ h
    compose σ τ υ e (result T) = cong result (subSub σ τ υ e T)
    compose σ τ υ e (bind A h) = cong₂ bind (subSub σ τ υ e A)
      (compose (liftS inner σ) (liftS inner τ) (liftS inner υ) (subSubAt inner σ τ υ e) h)

    move : ∀ σ l → (∀ i → σ (suc i) ≡ var (l + i)) → ∀ n f →
           sub σ (H.fixed n 1 f) ≡ H.fixed n l (sub σ f)
    move σ l e zero f = refl
    move σ l e (suc n) f rewrite move σ l e n (App f (var (suc n))) | e n = refl

  under : ∀ n → sub (consSub (var n) (raise (n + 2))) body ≡
          H.recTy (subHeader (raise (n + 2)) indices) (H.family p (n + 2)) (var n)
  under n = let l = n + 2
                σ = consSub (var n) (raise l)
            in H.sub-rec σ (subHeader (raise 1) indices) (H.family p 1) (var 0) ∙
               cong₂ (λ h t → H.recTy h t (var n))
                 (compose σ (raise 1) (raise l) (λ _ → refl) indices)
                 (move σ l (λ _ → refl) p (var (suc p)))

-- base ends in self followed by p parameters. Both headers are resolved there.
module Branch (base : Context) (p : Nat) (indices ctor : Header) (j : Nat) where
  motive = H.motiveTy indices (H.family p 0) j
  Γ = param (param base (signature ctor)) (ren suc motive)
  h = subHeader (λ i → var (suc (suc i))) ctor
  n = arity h
  Δ = bodyContext Γ h
  ix = subHeader (λ i → var ((n + 2) + i)) indices
  module S = Scan Δ p (n + 2) ix
  M = var n
  K = var 1
  parent = H.saturated h K
  R = H.recTy ix S.T M
  module Result = ResultType p indices
  same-result : sub (consSub M (Result.raise (n + 2))) Result.body ≡ R
  same-result = Result.under n

  record Inputs : Set where
    constructor inputs
    field
      fresh : rigid (suc p) base ≡ true
      valid : Valid Γ
      constructor-ok : Γ ⊢ K ∶ signature h
      scope : Valid Δ
      family-ok : Δ ⊢ S.T ∶ signature ix
      motive-ok : Δ ⊢ M ∶ H.motiveTy ix S.T j

  record Method : Set where
    constructor method
    field
      context : Inputs
      fields : S.Row n
      {F} : Term
      endpoint : S.Occurrence parent (result F)

    open Inputs context public
    module Checked = S.Checked {j = j} scope family-ok motive-ok
    P = S.Occurrence.goal endpoint M
    type = close h (S.arrows M fields P)
    formed : Formed Γ type
    formed = close-formed h valid constructor-ok
      (Checked.arrows-formed fields (Checked.formed endpoint))

    at-parent : Sub → Term → Term
    at-parent σ f = App (H.apps f (C.mapList (sub σ) (S.Occurrence.indices endpoint)))
                        (feed h σ (sub (outside h σ) K))
    target : Sub → Term
    target σ = at-parent σ (sub σ M)
    right : Sub → Term → Term → Term
    right σ r b = S.pass M fields σ r (feed h σ b)

    -- The same substitution fixes parameters, fields, the constructor and the motive.
    step : ∀ {Θ σ r b} → Assigns Δ Θ σ → Valid Θ → Θ ⊢ r ∶ sub σ R →
           Θ ⊢ b ∶ sub (outside h σ) type →
           Both (Θ ⊢ at-parent σ r ∶ target σ) (Θ ⊢ right σ r b ∶ target σ)
    step {σ = σ} a g r b
      with Checked.give endpoint a g r
         | Checked.pass-typed fields P a g r (feed-typed {Γ} h (S.arrows M fields P) a b)
    ... | lhs | rhs rewrite applied-sub h σ K | H.sub-apps σ M (S.Occurrence.indices endpoint) =
      both lhs rhs

  prepare : Nat → rigid (suc p) base ≡ true → Attempt Inputs
  prepare k ok =
    andThen (decision (WithBudget.replay k Γ (signature h) K)) λ { (checked g _ c) →
    andThen (decision (WithBudget.replay k Δ (signature ix) S.T)) λ { (checked d _ t) →
    andThen (decision (WithBudget.replay k Δ (H.motiveTy ix S.T j) M)) λ { (checked _ _ m) →
    done (inputs ok g c d t m) } } }

  assemble : Nat → Inputs → Attempt Method
  assemble k a =
    let open Inputs a
        v = Rules.right (H.leaf h valid constructor-ok)
    in andThen (S.collect k scope n) λ fs →
       andThen (S.inspect k scope v) λ where
         (S.ordinary _ _ _) → invalid
         (S.recursive {bind _ _} _) → invalid
         (S.recursive {result _} e) → done (method a fs e)

  check : Nat → Attempt Method
  check k with rigid (suc p) base in eq
  ... | false = invalid
  ... | true = andThen (prepare k eq) (assemble k)
