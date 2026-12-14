{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module BytesSym where

-- Work in the function grammar until the list and brand are ready.
module C where
  open import FunctionTerms
  open import FunctionTyping using (Context; Valid; param; param✓; _⊢_∶_; renameTyped;
                                  weakenP; apply′; variable′; hereP; substitute)
  open import FunctionNormalization using (outcome; accepted; module WithBudget)
  open import FunctionConversion using (U)
  open import KeyPayloads using (instanceAt)
  open import ResolvedKeyConversion using (up; siteHead)
  import KeyPayloadTyping as K
  import ByteListInputs as I
  import ByteListTyping as T
  import ByteArguments as B
  import OctetKeys as O
  import SequenceKeys as S
  import ByteSequence as L
  module D = T.Applied

  listCheck : outcome (WithBudget.replay 6 I.src (U 0) I.list) ≡ accepted
  listCheck = refl
  symCheck : outcome (WithBudget.replay 6 I.src (U 0) (var 12)) ≡ accepted
  symCheck = refl

  A = sub D.σ₄ I.list
  f = sub L.Proof.σ S.adapter
  X = up 25 K.key
  a : D.dst ⊢ A ∶ U 0
  a = substitute D.loaded (O.term (WithBudget.replay 6 I.src (U 0) I.list) listCheck)
  symT : D.dst ⊢ X ∶ U 0
  symT = substitute D.loaded (O.term (WithBudget.replay 6 I.src (U 0) (var 12)) symCheck)
  adapt : D.dst ⊢ f ∶ Pi A (ren suc X)
  adapt = L.typed

  -- One site for the brand of ByteString.
  Γ = param D.dst (var 25)
  site : D.dst ⊢ var 25 ∶ U 0
  site = B.raise 25 D.dst {K.Γ} refl (K.slot 0 refl)
  valid : Valid Γ
  valid = param✓ T.valid site
  b = App (up 26 (instanceAt 12)) (var 0)
  brand : Γ ⊢ b ∶ ren suc X
  brand = apply′ (B.raise 26 Γ {K.Γ} refl (siteHead 0)) (variable′ hereP)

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
  import ByteWrapper as D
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

    -- Plug any source list into the checked constructor computation.
    fill : ∀ {x} → Γ ⊢ x ∶ A → Assigns (param D.source (var 4)) dst
             (consSub (ren suc (ren suc (ren suc x))) σ₃)
    fill p = assignParam loaded (renameTyped weakenP (renameTyped weakenP (renameTyped weakenP p)))

    module On (x : Term) (p : Γ ⊢ x ∶ A) where
      lift : Term → Term
      lift t = ren suc (ren suc (ren suc t))
      τ = consSub (lift x) σ₃
      start : dst ⊢ App (sub σ₃ D.adapter) (sub τ D.wrapped) ∶ lift X
      start = substitute (fill p) (resultTerm (evidence (Run.replay 6 argumentContext (var 7) call) before))
      selected : dst ⊢ sub τ branch ∶ lift X
      selected = substitute (fill p) (resultTerm (evidence (Run.replay 6 argumentContext (var 7) branch) after))

      -- The two ends of the constructor step use the very same substitution.
      match : sub τ (sub D.σ (embed D.Step.lhs)) ≡ App (sub σ₃ D.adapter) (sub τ D.wrapped)
      match = cong (sub τ) D.match
      result : sub τ (sub D.σ (embed D.Step.rhs)) ≡ sub τ branch
      result = cong (sub τ) D.branch

      read : sub τ branch ⇒ sub τ (App (var 4) (Get on D.slot D.payload))
      read = subStep τ τ (λ i → stay (τ i)) D.read
      finish : sub τ (App (var 4) (Get on D.slot D.payload)) ⇒ lift (App f x)
      finish = subStep τ τ (λ i → stay (τ i)) D.finish

open import Agda.Builtin.Bool using (true)
open import RawTerms true
open import RawConversion true using (U)
open import RawTyping true
open import FunctionEmbedding using (context; typed)
import FunctionEmbedding as E
open import TargetEmbedding using (embed; shift)
import FunctionTerms as F
import FunctionTyping as FT
import ByteWrapper as D
import ByteListInputs as I
import ByteListTyping as T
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
  module Call (x : F.Term) (arg : Γ FT.⊢ x ∶ A) where
    open Public.On (embed (F.ren suc x)) (typed (FT.renameTyped FT.weakenP arg)) public

    -- The application after projection is the original call under the new declarations.
    resume : lift (App (embed (F.ren suc f)) (embed (F.ren suc x))) ≡
             lift (embed (F.ren suc (F.App f x)))
    resume = refl

module Bytes = Assemble T.Applied.dst (F.var 25) C.X C.A C.f C.b C.valid C.symT C.a C.adapt C.brand

open import OptionWire using (Byte)
import SequenceKeys as S
import ByteSequence as L

module OnList (xs : List Byte) where
  xsTerm = S.Calculation.sourceList L.Proof.σ (L.Proof.positions xs)
  module Call = Bytes.Call xsTerm (I.Bytes.Public.pieces xs)
