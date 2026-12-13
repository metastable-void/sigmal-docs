{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

open import Agda.Builtin.Bool using (Bool)
module RawChecking (records : Bool) where

open import RawTerms records
open import RawConversion records using (U; Both; both; Empty; Absent; Select; first; skip; pick; agrees)
open import RawDefinitions records
open import RawTyping records using (module Judgments; Context; param; local; nil; env;
  Lookup; hereP; hereD; skipP; skipD; Covers)
open import Agda.Builtin.Unit using (tt)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawEquality records public using (Judgment; yes; no; incomplete; Decide)
open import RawEquality records using (module Answers)
import RawTyping records as Ty
import RecordConversion as RC
import LiteralInputs as L
import RecordHeads as H
import ProjectionInference as P

Position : Context → Nat → Set
Position Γ i = Σ Term (Lookup Γ i)

lookup : (Γ : Context) (i : Nat) → Decide (Position Γ i)
lookup nil i = no (λ { (_ , ()) })
lookup (param Γ A) zero = yes (_ , hereP)
lookup (local Γ A v) zero = yes (_ , hereD)
lookup (param Γ A) (suc i) with lookup Γ i
... | yes (_ , p) = yes (_ , skipP p)
... | no unavailable = no (λ { (_ , skipP p) → unavailable (_ , p) })
lookup (local Γ A v) (suc i) with lookup Γ i
... | yes (_ , p) = yes (_ , skipD p)
... | no unavailable = no (λ { (_ , skipD p) → unavailable (_ , p) })

-- Everything the syntax-directed checker needs from a conversion relation.
module Model (Rel : Env → Term → Term → Set) where
  open Judgments Rel

  data View (e : Enabled records) (Γ : Context) (T : Term) : Set where
    view : ∀ {ks R i} → Row e Γ ks R i → Γ ⊢ T ∶ U i → Rel (env Γ) T R → View e Γ T

  record Support : Set₁ where
    field
      RecordHead : Enabled records → Context → Term → Set
      validType : ∀ {Γ t T} → Valid Γ → Γ ⊢ t ∶ T → Formed Γ T
      uniqueT : ∀ {Γ t A B} → Valid Γ → Γ ⊢ t ∶ A → Γ ⊢ t ∶ B → Rel (env Γ) A B
      domains : ∀ {E A B C D} → Rel E (Pi A B) (Pi C D) → Rel E A C
      tail : ∀ {e Γ ks B i A x} → Valid Γ → Γ ⊢ x ∶ A → Row e (param Γ A) ks B i →
             Row e Γ ks (B [ x ]) i
      see : ∀ {Γ T} e → Valid Γ → Formed Γ T → RecordHead e Γ T → View e Γ T
      inputs : ∀ {Γ ks R i js T xs A} e → Valid Γ → Row e Γ ks R i → Rel (env Γ) T R →
               Γ ⊢ Rec e js T xs ∶ A → Both (Covers ks js) (Entries e Γ js xs R)
      needsLiteral : ∀ {Γ js T xs A} e → Γ ⊢ Rec e js T xs ∶ A → RecordHead e Γ T
      needsProjection : ∀ {Γ r T k A} e → Valid Γ → Γ ⊢ r ∶ T → Γ ⊢ Get e k r ∶ A →
                        RecordHead e Γ T
      choose : ∀ {Γ r T} e → Valid Γ → Γ ⊢ r ∶ T → ∀ k → RecordHead e Γ T →
               Decide (Σ Term (λ A → Γ ⊢ Get e k r ∶ A))

module Using (Rel : Env → Term → Term → Set) (s : Model.Support Rel) where
  private
    module J = Judgments Rel
  open J hiding (complete; value)
  open Formed
  open Model Rel using (view)
  open Model.Support s

  Typed : Context → Term → Set
  Typed Γ t = Σ Term (λ A → Γ ⊢ t ∶ A)

  lookupOf : ∀ {Γ i T} → Γ ⊢ var i ∶ T → Position Γ i
  lookupOf (variable′ x) = _ , x
  lookupOf (convert p _ _) = lookupOf p

  -- Rigid declarations have already been bound as outer assumptions.
  unresolved : ∀ {Γ c T} → Γ ⊢ node (constant c) end ∶ T → Empty
  unresolved (convert p _ _) = unresolved p

  SortHead : Context → Term → Set
  SortHead Γ T = Σ Nat (λ i → Rel (env Γ) T (U i))

  record ProductHead (Γ : Context) (T : Term) : Set where
    pattern
    constructor head
    field
      dom cod : Term
      wellFormed : Formed Γ (Pi dom cod)
      exposes : Rel (env Γ) T (Pi dom cod)

  -- These queries receive evidence that their input types have already checked.
  record Conversion (E : Set) : Set where
    field
      compare : ∀ {Γ A B} → Valid Γ → Formed Γ A → Formed Γ B → Judgment E (Rel (env Γ) A B)
      asSort : ∀ {Γ T} → Valid Γ → Formed Γ T → Judgment E (SortHead Γ T)
      asRecord : ∀ {Γ T} (e : Enabled records) → Valid Γ → Formed Γ T → Judgment E (RecordHead e Γ T)
      asProduct : ∀ {Γ T} → Valid Γ → Formed Γ T → Judgment E (ProductHead Γ T)

  record Applied (Γ : Context) (f a : Term) : Set where
    pattern
    constructor call
    field
      dom cod : Term
      operator : Γ ⊢ f ∶ Pi dom cod
      operand′ : Γ ⊢ a ∶ dom

  callParts : ∀ {Γ f a T} → Γ ⊢ App f a ∶ T → Applied Γ f a
  callParts (apply′ f x) = call _ _ f x
  callParts (convert p _ _) = callParts p

  argumentBy : ∀ {Γ f x A R i} → Γ ⊢ A ∶ U i →
               (∀ {C D} → Γ ⊢ f ∶ Pi C D → Rel (env Γ) C A) →
               Γ ⊢ App f x ∶ R → Γ ⊢ x ∶ A
  argumentBy a domain p with callParts p
  ... | call _ _ op x = convert x a (domain op)

  lambdaInputs : ∀ {Γ A B t T} → Γ ⊢ Lam A B t ∶ T →
                 Both (Formed Γ A) (Both (Formed (param Γ A) B) (param Γ A ⊢ t ∶ B))
  lambdaInputs (lambda a b t) = both (atLevel _ a) (both (atLevel _ b) t)
  lambdaInputs (convert p _ _) = lambdaInputs p

  record LetParts (Γ : Context) (A v t : Term) : Set where
    pattern
    constructor definition
    field
      annotation : Formed Γ A
      value : Γ ⊢ v ∶ A
      bodyType : Typed (local Γ A v) t

  letParts : ∀ {Γ A v t T} → Γ ⊢ Let A v t ∶ T → LetParts Γ A v t
  letParts (let′ a x t) = definition (atLevel _ a) x (_ , t)
  letParts (convert p _ _) = letParts p

  -- The replay evidence depends only on the interface and its dependency context.
  module ReplayEvidence where
    record Interface (Γ : Context) (T t : Term) : Set where
      pattern
      constructor checked
      field
        contextOK : Valid Γ
        resultType : Formed Γ T
        resultTerm : Γ ⊢ t ∶ T

  -- All conversion questions concern types that have already checked.
  module Requests where
    data Question : Set where
      compareTypes : ∀ {Γ A B} → Valid Γ → Formed Γ A → Formed Γ B → Question
      exposeRecord : ∀ {Γ T} → Enabled records → Valid Γ → Formed Γ T → Question
      exposeSort exposeProduct : ∀ {Γ T} → Valid Γ → Formed Γ T → Question

    Claim : Question → Set
    Claim (compareTypes {Γ} {A} {B} _ _ _) = Rel (env Γ) A B
    Claim (exposeRecord {Γ} {T} e _ _) = RecordHead e Γ T
    Claim (exposeSort {Γ} {T} _ _) = SortHead Γ T
    Claim (exposeProduct {Γ} {T} _ _) = ProductHead Γ T

    query : ∀ {E} → Conversion E → (q : Question) → Judgment E (Claim q)
    query c (compareTypes g a b) = Conversion.compare c g a b
    query c (exposeRecord e g p) = Conversion.asRecord c e g p
    query c (exposeSort g p) = Conversion.asSort c g p
    query c (exposeProduct g p) = Conversion.asProduct c g p

    data Plan (P : Set) : Set where
      prove : P → Plan P
      refute : (P → Empty) → Plan P
      ask : (q : Question) → (Claim q → Plan P) → (P → Claim q) → Plan P

    -- A later judgment Q must imply the prerequisite P. That gives the
    -- caller its counterproof if the prerequisite fails.
    require : ∀ {P Q} → Plan P → (Q → P) → (P → Plan Q) → Plan Q
    require (prove p) needed next = next p
    require (refute absent) needed next = refute (λ q → absent (needed q))
    require (ask q then necessary) needed next =
      ask q (λ p → require (then p) needed next) (λ result → necessary (needed result))

    run : ∀ {E P} → Conversion E → Plan P → Judgment E P
    run c (prove p) = yes p
    run c (refute absent) = no absent
    run c (ask q then necessary) with query c q
    ... | yes p = run c (then p)
    ... | no absent = no (λ result → absent (necessary result))
    ... | incomplete e = incomplete e

  module Persistence where
    open Requests

    on-yes : ∀ {E P} (c : Conversion E) q (next : Claim q → Plan P) needed p →
             query c q ≡ yes p → run c (ask q next needed) ≡ run c (next p)
    on-yes c q next needed p eq with query c q | eq
    ... | yes .p | refl = refl

    on-no : ∀ {E P} (c : Conversion E) q (next : Claim q → Plan P) needed absent →
            query c q ≡ no absent → run c (ask q next needed) ≡ no (λ x → absent (needed x))
    on-no c q next needed absent eq with query c q | eq
    ... | no .absent | refl = refl

    open Answers public

    persist : ∀ {E P} (low high : Conversion E) →
              (∀ q → Settled (query low q) → query high q ≡ query low q) →
              (plan : Plan P) → Settled (run low plan) → run high plan ≡ run low plan
    persist low high consistent (prove _) _ = refl
    persist low high consistent (refute _) _ = refl
    persist low high consistent (ask q next needed) settled with query low q in original
    ... | incomplete _ with settled
    ...   | ()
    persist low high consistent (ask q next needed) settled | yes p =
      on-yes high q next needed p (consistent q at-b ∙ original)
      ∙ persist low high consistent (next p) settled
      where
        at-b : Settled (query low q)
        at-b rewrite original = proved
    persist low high consistent (ask q next needed) settled | no absent =
      on-no high q next needed absent (consistent q at-b ∙ original)
      where
        at-b : Settled (query low q)
        at-b rewrite original = refuted

  module RecordRules where
    keys : Term → List Nat
    keys (RCons _ k _ B) = k ∷ keys B
    keys _ = []

    keysOf : ∀ {e Γ ks R i} → Row e Γ ks R i → ks ≡ keys R
    keysOf emptyRow = refl
    keysOf (column {k} _ _ b) = cong (k ∷_) (keysOf b)

    Declaration : Enabled records → Context → Term → Set
    Declaration e Γ R = Σ Nat (Row e Γ (keys R) R)

    fromCons : ∀ {e Γ k A B T} → Γ ⊢ RCons e k A B ∶ T → Declaration e Γ (RCons e k A B)
    fromCons (convert p _ _) = fromCons p
    fromCons (table′ (column n a b)) with keysOf b
    ... | refl = _ , column n a b

    columnParts : ∀ {e d Γ js k A B i} → Row e Γ js (RCons d k A B) i →
                  Both (Absent k (keys B)) (Both (Formed Γ A) (Declaration e (param Γ A) B))
    columnParts (column n a b) with keysOf b
    ... | refl = both n (both (atLevel _ a) (_ , b))

    receiver : ∀ {e Γ k r T} → Γ ⊢ Get e k r ∶ T → Typed Γ r
    receiver (get′ _ t _) = _ , t
    receiver (convert p _ _) = receiver p

  module Rules where
    open RecordRules
    open Requests
    open ReplayEvidence

    checking : ∀ {Γ t A} → Valid Γ → Formed Γ A → Plan (Typed Γ t) → Plan (Γ ⊢ t ∶ A)
    checking g a typed = require typed (λ p → _ , p) λ { (_ , p) →
      ask (compareTypes g (validType g p) a)
          (λ eq → prove (convert p (formation a) eq)) (uniqueT g p) }

    formationOf : ∀ {Γ t} → Valid Γ → Plan (Typed Γ t) → Plan (Formed Γ t)
    formationOf g typed = require typed (λ a → _ , formation a) λ { (_ , p) →
      ask (exposeSort g (validType g p))
          (λ { (i , eq) → prove (atLevel i (convert p (universe′ i) eq)) })
          (λ a → _ , uniqueT g p (formation a)) }

    FunctionAt : Context → Term → Set
    FunctionAt Γ f = Σ Term (λ A → Σ Term (λ B → Γ ⊢ f ∶ Pi A B))

    functionOf : ∀ {Γ f} → Valid Γ → Plan (Typed Γ f) → Plan (FunctionAt Γ f)
    functionOf g typed = require typed (λ { (_ , _ , p) → _ , p }) λ { (_ , p) →
      ask (exposeProduct g (validType g p))
          (λ { (head A B formed eq) → prove (A , B , convert p (formation formed) eq) })
          (λ { (A , B , q) → head A B (validType g q) (uniqueT g p q) }) }

    checkArgument : ∀ {Γ f a A B} → Valid Γ → Γ ⊢ f ∶ Pi A B → Plan (Typed Γ a) →
                    Plan (Typed Γ (App f a))
    checkArgument {Γ} {f} {a} {A} g opProof possible with productParts (formation (validType g opProof))
    ... | both dom _ = require (checking g dom possible) needed (λ x → prove (_ , apply′ opProof x))
      where
        needed : Typed Γ (App f a) → Γ ⊢ a ∶ A
        needed (_ , p) = argumentBy (formation dom) (λ f → domains (uniqueT g f opProof)) p

    left : ∀ {A B : Set} → Both A B → A
    left (both a b) = a

    right : ∀ {A B : Set} → Both A B → B
    right (both a b) = b

    decide : ∀ {P} → Decide P → Plan P
    decide (yes p) = prove p
    decide (no n) = refute n

    -- Every initializer lives in the caller's context. Its plan is requested
    -- by key, in declaration order, only after the entire key list checks.
    InitPlans : Context → (js : List Nat) → Fields (slots js) → Set
    InitPlans Γ js xs = ∀ {k} (p : Select k js) → Plan (Typed Γ (pick p xs))

    Positions : Enabled records → List Nat → List Nat → Set
    Positions on = L.Positions

    selected : ∀ {Γ js xs ks R i} (e : Enabled records) → Valid Γ → Row e Γ ks R i →
               Entries e Γ js xs R → Positions e js ks
    selected on g emptyRow J.complete = tt
    selected on g (column _ _ b) (J.value p x rest) = both p (selected on g (tail g x b) rest)

    atKey : ∀ {e d Γ js xs k A B} (p : Select k js) → Entries e Γ js xs (RCons d k A B) →
            Both (Γ ⊢ pick p xs ∶ A) (Entries e Γ js xs (B [ pick p xs ]))
    atKey {xs = xs} p (J.value q x rest) rewrite agrees p q xs = both x rest

    literalAnnotation : ∀ {e Γ js T xs A} → Γ ⊢ Rec e js T xs ∶ A → Formed Γ T
    literalAnnotation (convert p _ _) = literalAnnotation p
    literalAnnotation (literal′ _ t _ _ _) = atLevel _ t

    checkEntries : ∀ {Γ js xs R i} e → Valid Γ → ∀ ks → Row e Γ ks R i →
                   Positions e js ks → InitPlans Γ js xs → Plan (Entries e Γ js xs R)
    checkEntries on g [] emptyRow _ _ = prove J.complete
    checkEntries on g (k ∷ ks) (column _ a b) (both p ps) plans =
      require (checking g (atLevel _ a) (plans p)) (λ es → left (atKey p es)) λ x →
      require (checkEntries on g ks (tail g x b) ps plans)
              (λ es → right (atKey p es)) λ rest →
      prove (J.value p x rest)

    checkLiteral : ∀ {Γ T js xs} e → Valid Γ → Formed Γ T → RecordHead e Γ T →
                   InitPlans Γ js xs → Plan (Typed Γ (Rec e js T xs))
    checkLiteral {js = js} on g a witness plans with see on g a witness
    ... | view {ks} h t eq =
      require (decide (L.covers ks js)) (λ { (_ , p) → left (inputs on g h eq p) }) λ c →
      require (decide (L.positions js ks)) (λ { (_ , p) → selected on g h (right (inputs on g h eq p)) }) λ ps →
      require (checkEntries on g ks h ps plans) (λ { (_ , p) → right (inputs on g h eq p) }) λ es →
      prove (_ , literal′ h t eq c es)

    mutual
      infer : ∀ {Γ} → Valid Γ → (t : Term) → Plan (Typed Γ t)
      infer {Γ} g (var i) with lookup Γ i
      ... | yes (_ , p) = prove (_ , variable′ p)
      ... | no absent = refute (λ { (_ , p) → absent (lookupOf p) })
      infer g (node (constant c) end) = refute (λ { (_ , p) → unresolved p })
      infer g (U i) = prove (_ , universe′ i)
      infer g (Pi A B) =
        require (formationOf g (infer g A)) (λ { (_ , p) → left (productParts p) }) λ { (atLevel _ a) →
        let inner = param✓ g a in
        require (formationOf inner (infer inner B)) (λ { (_ , p) → right (productParts p) }) λ { (atLevel _ b) →
        prove (_ , product a b) } }
      infer g (Lam A B t) =
        require (formationOf g (infer g A)) (λ { (_ , p) → left (lambdaInputs p) }) λ { (atLevel _ a) →
        let inner = param✓ g a in
        require (formationOf inner (infer inner B)) (λ { (_ , p) → left (right (lambdaInputs p)) }) λ cod →
        require (checking inner cod (infer inner t)) (λ { (_ , p) → right (right (lambdaInputs p)) }) λ body →
        prove (_ , lambda a (formation cod) body) }
      infer g (App f a) =
        require (functionOf g (infer g f)) (λ { (_ , p) → _ , _ , Applied.operator (callParts p) })
          (λ { (_ , _ , opProof) → checkArgument g opProof (infer g a) })
      infer g (Let A v t) =
        require (formationOf g (infer g A)) (λ { (_ , p) → LetParts.annotation (letParts p) }) λ dom →
        require (checking g dom (infer g v)) (λ { (_ , p) → LetParts.value (letParts p) }) λ x →
        let inner = local✓ g (formation dom) x in
        require (infer inner t) (λ { (_ , p) → LetParts.bodyType (letParts p) }) λ { (_ , body) →
        prove (_ , let′ (formation dom) x body) }
      infer g (RNil e) = prove (_ , table′ (emptyRow {e = e}))
      infer g R@(RCons e k A B) =
        require (row e g R) (λ { (_ , p) → fromCons p }) λ { (_ , h) →
        prove (_ , table′ h) }
      infer g (Get on k r) =
        require (infer g r) (λ { (_ , p) → receiver p }) λ { (_ , t) →
        ask (exposeRecord on g (validType g t)) (λ h → decide (choose on g t k h))
          (λ { (_ , p) → needsProjection on g t p }) }

      infer g (Rec on js T xs) =
        require (formationOf g (infer g T)) (λ { (_ , p) → literalAnnotation p }) λ a →
        ask (exposeRecord on g a)
            (λ h → checkLiteral on g a h (initializers g js xs))
            (λ { (_ , p) → needsLiteral on p })

      initializers : ∀ {Γ} → Valid Γ → ∀ js xs → InitPlans Γ js xs
      initializers g [] end ()
      initializers g (_ ∷ js) (x ▹ xs) (first _ _) = infer g x
      initializers g (_ ∷ js) (x ▹ xs) (skip _ p) = initializers g js xs p

      row : ∀ {Γ} e → Valid Γ → ∀ R → Plan (Declaration e Γ R)
      row on g (RNil on) = prove (0 , emptyRow)
      row on g (RCons on k A B) =
        require (decide (RC.absent k (keys B))) (λ { (_ , h) → left (columnParts h) }) λ n →
        require (formationOf g (infer g A)) (λ { (_ , h) → left (right (columnParts h)) }) λ { (atLevel _ a) →
        require (row on (param✓ g a) B) (λ { (_ , h) → right (right (columnParts h)) }) λ { (_ , b) →
        prove (_ , column n a b) } }
      row e g (var _) = refute (λ { (_ , ()) })
      row e g (U _) = refute (λ { (_ , ()) })
      row e g (node (constant _) end) = refute (λ { (_ , ()) })
      row e g (Pi _ _) = refute (λ { (_ , ()) })
      row e g (Lam _ _ _) = refute (λ { (_ , ()) })
      row e g (App _ _) = refute (λ { (_ , ()) })
      row e g (Let _ _ _) = refute (λ { (_ , ()) })
      row e g (Get _ _ _) = refute (λ { (_ , ()) })
      row e g (Rec _ _ _ _) = refute (λ { (_ , ()) })

    validateContext : (Γ : Context) → Plan (Valid Γ)
    validateContext nil = prove nil✓
    validateContext (param Γ A) =
      require (validateContext Γ) (λ { (param✓ g _) → g }) λ g →
      require (formationOf g (infer g A)) (λ { (param✓ _ a) → atLevel _ a }) λ { (atLevel _ a) →
      prove (param✓ g a) }
    validateContext (local Γ A v) =
      require (validateContext Γ) (λ { (local✓ g _ _) → g }) λ g →
      require (formationOf g (infer g A)) (λ { (local✓ _ a _) → atLevel _ a }) λ dom →
      require (checking g dom (infer g v)) (λ { (local✓ _ _ x) → x }) λ x →
      prove (local✓ g (formation dom) x)

    replayIn : ∀ {Γ} → Valid Γ → (T t : Term) → Plan (Interface Γ T t)
    replayIn g T t =
      require (formationOf g (infer g T)) Interface.resultType λ a →
      require (checking g a (infer g t)) Interface.resultTerm λ p →
      prove (checked g a p)

    replay : (Γ : Context) (T t : Term) → Plan (Interface Γ T t)
    replay Γ T t = require (validateContext Γ) Interface.contextOK (λ g → replayIn g T t)

  module Check {E : Set} (conversion : Conversion E) where
    open ReplayEvidence public
    open Rules public using (FunctionAt)

    private
      continue : ∀ {P Q} → Judgment E P → (Q → P) →
                 (Requests.Plan P → Requests.Plan Q) → Judgment E Q
      continue (yes p) needed step = Requests.run conversion (step (Requests.prove p))
      continue (no absent) needed step = no (λ q → absent (needed q))
      continue (incomplete e) needed step = incomplete e

    checking : ∀ {Γ t A} → Valid Γ → Formed Γ A → Judgment E (Typed Γ t) → Judgment E (Γ ⊢ t ∶ A)
    checking g a typed = continue typed (λ p → _ , p) (Rules.checking g a)

    formationOf : ∀ {Γ t} → Valid Γ → Judgment E (Typed Γ t) → Judgment E (Formed Γ t)
    formationOf g typed = continue typed (λ a → _ , formation a) (Rules.formationOf g)

    functionOf : ∀ {Γ f} → Valid Γ → Judgment E (Typed Γ f) → Judgment E (FunctionAt Γ f)
    functionOf g typed = continue typed (λ { (_ , _ , p) → _ , p }) (Rules.functionOf g)

    checkArgument : ∀ {Γ f a A B} → Valid Γ → Γ ⊢ f ∶ Pi A B → Judgment E (Typed Γ a) →
                    Judgment E (Typed Γ (App f a))
    checkArgument g opProof possible =
      continue possible (λ { (_ , p) → _ , Applied.operand′ (callParts p) }) (Rules.checkArgument g opProof)

    infer : ∀ {Γ} → Valid Γ → (t : Term) → Judgment E (Typed Γ t)
    infer g t = Requests.run conversion (Rules.infer g t)

    validateContext : (Γ : Context) → Judgment E (Valid Γ)
    validateContext Γ = Requests.run conversion (Rules.validateContext Γ)

    replay : (Γ : Context) (T t : Term) → Judgment E (Interface Γ T t)
    replay Γ T t = Requests.run conversion (Rules.replay Γ T t)

RecordHead : Enabled records → Context → Term → Set
RecordHead on Γ T = H.Exposes Γ T H.recordType

private
  fixedOrder : Model.Support In
  Model.Support.RecordHead fixedOrder = RecordHead
  Model.Support.validType fixedOrder = Ty.typeFormed
  Model.Support.uniqueT fixedOrder _ = Ty.unique
  Model.Support.domains fixedOrder p with localPiInjective p
  ... | both eq _ = eq
  Model.Support.tail fixedOrder _ x = Ty.subRow (Ty.argument x)
  Model.Support.see fixedOrder on g (Ty.atLevel _ t) (H.declaration h eq) =
    Model.view h (L.atDeclarationLevel g t (Ty.table′ h) eq) eq
  Model.Support.inputs fixedOrder on _ = L.inputs
  Model.Support.needsLiteral fixedOrder on = L.shape
  Model.Support.needsProjection fixedOrder on _ = P.needsRecord
  Model.Support.choose fixedOrder on _ t k h = P.lookup t k (yes h)

open Using In fixedOrder public
open Ty using (_⊢_∶_)

-- Recover the argument at the domain of any checked type of the operator.
argumentAt : ∀ {Γ f x A B R i} → Γ ⊢ A ∶ U i → Γ ⊢ f ∶ Pi A B →
             Γ ⊢ App f x ∶ R → Γ ⊢ x ∶ A
argumentAt a f = argumentBy a λ op → Rules.left (localPiInjective (Ty.unique op f))
