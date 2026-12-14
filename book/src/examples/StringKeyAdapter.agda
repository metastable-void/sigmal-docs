{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module StringKeyAdapter where

-- Reserve a site for this wrapper after the checked list declarations.
module Source where
  open import Agda.Builtin.Maybe using (just)
  open import FunctionTerms
  open import FunctionTyping using (Context; Valid; param; param✓; _⊢_∶_; Assigns; variable′;
                                   hereP; substitute)
  open import FunctionNormalization using (module WithBudget)
  open import FunctionConversion using (U)
  open import KeyPayloads using (instanceAt)
  open import ResolvedKeyConversion using (up; siteHead)
  open import ScalarTyping using (callAt)
  open import ScalarInstall using (cast)
  open import SiteRenaming using (shift)
  open import ByteArguments using (raise; before)
  open import OctetKeys using (term)
  import KeyPayloadTyping as K
  import ByteListInputs as I
  import SequenceKeys as S

  listType : I.src ⊢ I.list ∶ U 0
  listType = term (WithBudget.replay 6 I.src (U 0) I.list) refl
  keyType : I.src ⊢ var 12 ∶ U 0
  keyType = term (WithBudget.replay 6 I.src (U 0) (var 12)) refl

  module At (i : Nat) (Δ : Context) (validList : Valid Δ) (prefix : before i Δ ≡ just K.Γ)
            (σ : Sub) (loaded : Assigns I.src Δ σ) (same : σ 12 ≡ up i K.key)
            (typed : Δ ⊢ sub σ S.adapter ∶ sub σ S.claim) where
    A = sub σ I.list
    f = sub σ S.adapter
    X = σ 12
    a : Δ ⊢ A ∶ U 0
    a = substitute loaded listType
    symT : Δ ⊢ X ∶ U 0
    symT = substitute loaded keyType
    adapt : Δ ⊢ f ∶ Pi A (ren suc X)
    adapt = typed

    H = up i (var 0)
    Γ = param Δ H
    valid : Valid Γ
    valid = param✓ validList (cast (sym (shift i (U 0))) (raise i Δ {K.Γ} prefix (K.slot 0 refl)))
    b = App (up (suc i) (instanceAt 12)) (var 0)
    brand : Γ ⊢ b ∶ ren suc X
    brand rewrite same = callAt (suc i) (var 0) K.key
      (raise (suc i) Γ {K.Γ} prefix (siteHead 0)) (variable′ hereP)

-- In the record grammar, instantiate the public wrapper at that payload.
module Link where
  open import Agda.Builtin.Bool using (true)
  open import RawTerms true
  open import RawConversion true using (U; _⇒_; subStep; stay)
  open import RawTyping true
  open import RawChecking true using (module ReplayEvidence; Judgment; yes; no; incomplete)
  open ReplayEvidence using (Interface)
  open Interface using (contextOK; resultTerm)
  open import RecordConversion using (Limit)
  open import RecordChecking using (module Run)
  open import RecordReplay using (outcome; accepted)
  open import RecordImports using (images)
  import StringKeyWrapper as D
  open import TargetEmbedding using (embed)

  evidence : ∀ {Γ T t} (j : Judgment Limit (Interface Γ T t)) → outcome j ≡ accepted → Interface Γ T t
  evidence (yes p) _ = p
  evidence (no _) ()
  evidence (incomplete _) ()
  checked = evidence (Run.replay 6 D.source D.claim D.adapter) D.ok

  -- A new variable stands for the list in the record literal.
  argumentContext = param D.source (var 4)
  call = App (ren suc D.adapter) D.wrapped
  branch = App (ren suc D.method) D.payload
  before : outcome (Run.replay 6 argumentContext (var 7) call) ≡ accepted
  before = refl
  after : outcome (Run.replay 6 argumentContext (var 7) branch) ≡ accepted
  after = refl

  vacant : ∀ {Δ} → Assigns nil Δ var
  Assigns.typed vacant ()
  Assigns.equations vacant ()

  -- Sym, a particular brand, a list type, and the conversion on that list.
  module Install (Γ : Context) (X b A f : Term) (g : Valid Γ)
      (symType : Γ ⊢ X ∶ U 0) (brand : Γ ⊢ b ∶ X) (list : Γ ⊢ A ∶ U 0)
      (fn : Γ ⊢ f ∶ Pi A (ren suc X)) where
    σ = images D.inputs (f ∷ A ∷ b ∷ X ∷ [])
    inputs : Assigns D.inputs Γ σ
    inputs = assignParam (assignParam (assignParam (assignParam vacant symType) brand) list) fn
    σ₁ = liftS inner σ
    σ₂ = liftS inner σ₁
    σ₃ = liftS inner σ₂
    Γ₁ = param Γ (sub σ D.kind)
    Γ₂ = param Γ₁ (sub σ₁ D.wrap)
    dst = param Γ₂ (sub σ₂ D.elim)
    family = underP D.kind inputs
    constructor′ = underP D.wrap family
    loaded : Assigns D.source dst σ₃
    loaded = underP D.elim constructor′

    extend : Valid D.source → Valid dst
    extend (param✓ (param✓ (param✓ _ p) q) r) =
      param✓ (param✓ (param✓ g (substitute inputs p)) (substitute family q)) (substitute constructor′ r)
    valid : Valid dst
    valid = extend (contextOK checked)
    typed : dst ⊢ sub σ₃ D.adapter ∶ sub σ₃ D.claim
    typed = substitute loaded (resultTerm checked)

    -- Only a list with an ordinary typing derivation can use this substitution.
    fill : ∀ {x} → Γ ⊢ x ∶ A → Assigns (param D.source (var 4)) dst
             (consSub (ren suc (ren suc (ren suc x))) σ₃)
    fill p = assignParam loaded (renameTyped weakenP (renameTyped weakenP (renameTyped weakenP p)))

    -- Compute on syntax separately from checking a substitution in the record grammar.
    module Reduce (x : Term) where
      lift : Term → Term
      lift t = ren suc (ren suc (ren suc t))
      τ = consSub (lift x) σ₃
      -- The two ends of the constructor step use the very same substitution.
      match : sub τ (sub D.σ (embed D.Step.lhs)) ≡ App (sub σ₃ D.adapter) (sub τ D.wrapped)
      match = cong (sub τ) D.match
      result : sub τ (sub D.σ (embed D.Step.rhs)) ≡ sub τ branch
      result = cong (sub τ) D.branch

      read : sub τ branch ⇒ sub τ (App (var 4) (Get on D.slot D.payload))
      read = subStep τ τ (λ i → stay (τ i)) D.read
      finish : sub τ (App (var 4) (Get on D.slot D.payload)) ⇒ lift (App f x)
      finish = subStep τ τ (λ i → stay (τ i)) D.finish

    module On (x : Term) (p : Γ ⊢ x ∶ A) where
      open Reduce x public
      start : dst ⊢ App (sub σ₃ D.adapter) (sub τ D.wrapped) ∶ lift X
      start = substitute (fill p) (resultTerm (evidence (Run.replay 6 argumentContext (var 7) call) before))
      selected : dst ⊢ sub τ branch ∶ lift X
      selected = substitute (fill p) (resultTerm (evidence (Run.replay 6 argumentContext (var 7) branch) after))

open import Agda.Builtin.Bool using (true)
open import RawTerms true
open import RawConversion true using (U)
open import RawTyping true
open import FunctionEmbedding using (context; typed)
import FunctionEmbedding as E
open import TargetEmbedding using (embed; shift)
import FunctionTerms as F
import FunctionTyping as FT
import StringKeyWrapper as D
import ByteListInputs as I
import FunctionConversion as FC

-- The function term is unchanged by the inclusion into the record grammar.
transport : ∀ {Γ X A f} H → Γ FT.⊢ f ∶ F.Pi A (F.ren suc X) →
  context (FT.param Γ H) ⊢ embed (F.ren suc f) ∶ Pi (embed (F.ren suc A)) (ren suc (embed (F.ren suc X)))
transport {X = X} H p with FT.renameTyped (FT.weakenP {A = H}) p
... | q rewrite F.renWeaken suc X with typed q
... | r rewrite shift (F.ren suc X) = r

module Assemble (Γ : FT.Context) (H X A f b : F.Term)
    (g : FT.Valid (FT.param Γ H)) (s : Γ FT.⊢ X ∶ FC.U 0)
    (a : Γ FT.⊢ A ∶ FC.U 0) (p : Γ FT.⊢ f ∶ F.Pi A (F.ren suc X))
    (brand : FT.param Γ H FT.⊢ b ∶ F.ren suc X) where
  module Public = Link.Install (context (FT.param Γ H)) (embed (F.ren suc X)) (embed b)
    (embed (F.ren suc A)) (embed (F.ren suc f)) (E.valid g)
    (typed (FT.renameTyped FT.weakenP s)) (typed brand)
    (typed (FT.renameTyped FT.weakenP a)) (transport {X = X} H p)
  type = sub Public.σ₃ D.claim
  term = sub Public.σ₃ D.adapter
  checked : Public.dst ⊢ term ∶ type
  checked = Public.typed
  module Reduce (x : F.Term) where
    open Public.Reduce (embed (F.ren suc x)) public

    -- The application after projection is the original call under the new declarations.
    resume : lift (App (embed (F.ren suc f)) (embed (F.ren suc x))) ≡
             lift (embed (F.ren suc (F.App f x)))
    resume = refl

  module Call (x : F.Term) (arg : Γ FT.⊢ x ∶ A) where
    open Reduce x public
    open Public.On (embed (F.ren suc x)) (typed (FT.renameTyped FT.weakenP arg)) using (start; selected) public

-- Both carriers use one resolved field. Each supplies its own site and list conversion.
import ByteArguments as B
import KeyPayloadTyping as K
import SequenceKeys as S
open import Agda.Builtin.Maybe using (just)
open import ResolvedKeyConversion using (up)
open import ClosedSymbols using (Key)
import RecordKeyReplay as Keys
module FromList (k : Key FC.Empty)
    (resolved : D.Labels.slot {table = k ∷ []} Keys.here ≡ D.slot)
    (i : Nat) (Δ : FT.Context) (g : FT.Valid Δ) (prefix : B.before i Δ ≡ just K.Γ)
    (σ : F.Sub) (loaded : FT.Assigns I.src Δ σ) (same : σ 12 ≡ up i K.key)
    (p : Δ FT.⊢ F.sub σ S.adapter ∶ F.sub σ S.claim) where
  payload : D.Labels.atSlot (k ∷ []) D.slot ≡ just k
  payload = cong (D.Labels.atSlot (k ∷ [])) (sym resolved) ∙ D.Labels.recover {table = k ∷ []} Keys.here

  module C = Source.At i Δ g prefix σ loaded same p
  open Assemble Δ C.H C.X C.A C.f C.b C.valid C.symT C.a C.adapt C.brand public
