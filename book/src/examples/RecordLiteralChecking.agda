{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordLiteralChecking where

open import Agda.Builtin.Sigma using (Σ; _,_)
open import FunctionTerms
open import FunctionConversion using (U)
open import LocalDefinitions using (In; instances)
open import FunctionTyping using (Context; nil; param; local; env; Valid; _⊢_∶_; Formed; atLevel; convert;
                                  Assigns; assignParam; substitute; param✓; Lookup; skipP; hereP; variable′)
open import FunctionChecking using (yes; no; module Rules)
open import FunctionNormalization using (natEq; module WithBudget)
open import ProfileAssumptions using (assignment; base)
open import RecordFieldComparison using (Field; labelled; Telescope; end; bind; Result;
                                         invalid; stopped; done; Attempt; pending; andThen; module Using)

-- Pull one entry from an untrusted list. The path also identifies the entries left behind.
data Remove (k : Nat) (v : Term) : List Field → List Field → Set where
  first : ∀ {rest} → Remove k v (labelled k v ∷ rest) rest
  skip : ∀ {f xs ys} → Remove k v xs ys → Remove k v (f ∷ xs) (f ∷ ys)

extract : ∀ {E} k xs → Result E (Σ Term (λ v → Σ (List Field) (Remove k v xs)))
extract k [] = invalid
extract k (labelled j v ∷ rest) with natEq k j
... | yes refl = done (v , rest , first)
... | no _ = andThen (extract k rest) λ { (w , ys , p) → done (w , labelled j v ∷ ys , skip p) }

data Layout {Γ : Context} : Telescope Γ → List Field → Set where
  empty : Layout end []
  entry : ∀ {k A} {a : Formed Γ A} {tail v xs ys} → Remove k v xs ys →
          Layout tail ys → Layout (bind k a tail) xs

align : ∀ {Γ E} (T : Telescope Γ) xs → Result E (Layout T xs)
align end [] = done empty
align end (_ ∷ _) = invalid
align (bind k a tail) xs = andThen (extract k xs) λ { (v , ys , p) →
  andThen (align tail ys) λ rest → done (entry p rest) }

-- An initializer stays in Δ. Only the field type is instantiated.
data Checked (Δ : Context) {Γ : Context} (σ : Sub) :
             (T : Telescope Γ) {xs : List Field} → Layout T xs → Set where
  finished : Checked Δ σ end empty
  checked : ∀ {k A} {a : Formed Γ A} {tail v xs ys} {p : Remove k v xs ys} {rest : Layout tail ys} →
            Δ ⊢ v ∶ sub σ A → Checked Δ (consSub v σ) tail rest →
            Checked Δ σ (bind k a tail) (entry p rest)

module Verify (budget : Nat) where
  open Using (WithBudget.service budget) using (inspect; check)

  values : ∀ {Γ Δ σ xs} (g : Valid Δ) (m : Assigns Γ Δ σ) (T : Telescope Γ)
           (layout : Layout T xs) → Attempt (Checked Δ σ T layout)
  values g m end empty = done finished
  values g m (bind k (atLevel i a) tail) (entry {v = v} p rest) =
    andThen (inspect (Rules.checking g (atLevel i (substitute m a)) (Rules.infer g v))) λ typed →
    andThen (values g (assignParam m typed) tail rest) λ checkedTail → done (checked typed checkedTail)

data Member (k : Nat) (v : Term) : List Field → Set where
  here : ∀ {xs} → Member k v (labelled k v ∷ xs)
  later : ∀ {f xs} → Member k v xs → Member k v (f ∷ xs)

selected : ∀ {k v xs ys} → Remove k v xs ys → Member k v xs
selected first = here
selected (skip p) = later (selected p)

restore : ∀ {k v j w xs ys} → Remove k v xs ys → Member j w ys → Member j w xs
restore first m = later m
restore (skip p) here = here
restore (skip p) (later m) = later (restore p m)

record Projection (Δ : Context) (k : Nat) (xs : List Field) : Set where
  pattern
  constructor found
  field
    value type : Term
    source : Member k value xs
    typing : Δ ⊢ value ∶ type

-- A slot records how each earlier initializer specializes the selected field type.
data Slot (k : Nat) {Γ : Context} (σ : Sub) :
          (T : Telescope Γ) {xs : List Field} → Layout T xs → Term → Term → Set where
  head : ∀ {A} {a : Formed Γ A} {tail v xs ys} {p : Remove k v xs ys} {rest : Layout tail ys} →
         Slot k σ (bind k a tail) (entry p rest) v (sub σ A)
  next : ∀ {j A} {a : Formed Γ A} {tail v xs ys} {p : Remove j v xs ys} {rest : Layout tail ys}
           {w B} → Slot k (consSub v σ) tail rest w B → Slot k σ (bind j a tail) (entry p rest) w B

module Variable where
  -- Open one opaque receiver as a block of fresh variables in declaration order.
  opened : ∀ {Γ} → Telescope Γ → Context
  opened {Γ} end = Γ
  opened (bind _ _ tail) = opened tail

  valid : ∀ {Γ} (T : Telescope Γ) → Valid Γ → Valid (opened T)
  valid end g = g
  valid (bind _ (atLevel _ p) tail) g = valid tail (param✓ g p)

  -- A layout has already matched the caller's entries by key.
  fill : ∀ {Γ xs} {T : Telescope Γ} → Sub → Layout T xs → Sub
  fill σ empty = σ
  fill σ (entry {v = v} _ rest) = fill (consSub v σ) rest

  supply : ∀ {Γ Δ σ xs} {T : Telescope Γ} {l : Layout T xs} →
           Assigns Γ Δ σ → Checked Δ σ T l → Assigns (opened T) Δ (fill σ l)
  supply m finished = m
  supply m (checked p rest) = supply (assignParam m p) rest

  specialize : ∀ {Γ Δ σ xs t A} {T : Telescope Γ} {l : Layout T xs} →
               Assigns Γ Δ σ → Checked Δ σ T l → opened T ⊢ t ∶ A →
               Δ ⊢ sub (fill σ l) t ∶ sub (fill σ l) A
  specialize m full = substitute (supply m full)

  -- Carry a variable and its type past the remaining fields.
  past : ∀ {Γ} → Telescope Γ → Ren
  past end i = i
  past (bind _ _ tail) i = past tail (suc i)

  raise : ∀ {Γ} → Telescope Γ → Term → Term
  raise end A = A
  raise (bind _ _ tail) A = raise tail (ren suc A)

  carry : ∀ {Γ i A} (T : Telescope Γ) → Lookup Γ i A → Lookup (opened T) (past T i) (raise T A)
  carry end p = p
  carry (bind _ _ tail) p = carry tail (skipP p)

  keeps : ∀ {Γ xs} {T : Telescope Γ} σ (l : Layout T xs) i → fill σ l (past T i) ≡ σ i
  keeps σ empty i = refl
  keeps σ (entry {v = v} _ rest) i = keeps (consSub v σ) rest (suc i)

  restores : ∀ {Γ xs} {T : Telescope Γ} σ (l : Layout T xs) A →
             sub (fill σ l) (raise T A) ≡ sub σ A
  restores σ empty A = refl
  restores σ (entry {v = v} _ rest) A =
    restores (consSub v σ) rest (ren suc A) ∙ subRen (consSub v σ) suc σ (λ _ → refl) A

  -- The same search identifies the fresh variable and the literal slot
  -- that replaces it for every caller.
  record Access {Γ : Context} (k : Nat) (T : Telescope Γ) : Set where
    pattern
    constructor access
    field
      index : Nat
      type : Term
      binding : Lookup (opened T) index type
      literal : ∀ {xs} σ (l : Layout T xs) →
                Slot k σ T l (fill σ l index) (sub (fill σ l) type)

  select : ∀ {Γ} (k : Nat) (T : Telescope Γ) → Attempt (Access k T)
  select k end = invalid
  select k (bind j {A} a tail) with natEq k j
  ... | yes refl = done (access (past tail 0) (raise tail (ren suc A)) (carry tail hereP) literal)
    where
      literal : ∀ {xs} σ (l : Layout (bind k a tail) xs) →
                Slot k σ (bind k a tail) l (fill σ l (past tail 0)) (sub (fill σ l) (raise tail (ren suc A)))
      literal σ (entry {v = v} _ rest)
        rewrite keeps (consSub v σ) rest 0 | restores (consSub v σ) rest (ren suc A)
              | subRen (consSub v σ) suc σ (λ _ → refl) A = head
  ... | no _ = andThen (select k tail) λ { (access i B p apply) →
      done (access i B p (λ { σ (entry _ rest) → next (apply _ rest) })) }

-- For every field position, the reduct comes from the supplied entries and
-- checks at the type obtained by reducing the earlier literal projections.
source-at : ∀ {Γ k σ xs v A} {T : Telescope Γ} {layout : Layout T xs} →
            Slot k σ T layout v A → Member k v xs
source-at (head {p = p}) = selected p
source-at (next {p = p} s) = restore p (source-at s)

preserves : ∀ {Γ Δ k σ xs v A} {T : Telescope Γ} {layout : Layout T xs} →
            Checked Δ σ T layout → Slot k σ T layout v A → Δ ⊢ v ∶ A
preserves (checked typed tail) head = typed
preserves (checked typed tail) (next s) = preserves tail s

Projections : Context → List Field → Set
Projections Γ entries = (k : Nat) → Attempt (Projection Γ k entries)

projectionsIn : ∀ budget {Γ} → Valid Γ → (fields entries : List Field) → Attempt (Projections Γ entries)
projectionsIn budget g fields entries =
  andThen (Using.check (WithBudget.service budget) g [] fields) λ T →
  andThen (align T entries) λ layout →
  let m = assignment (base g) in
  andThen (Verify.values budget g m T layout) λ full →
  done λ k → andThen (Variable.select k T) λ p →
    done (found _ _ (source-at (Variable.Access.literal p var layout))
          (Variable.specialize m full (variable′ (Variable.Access.binding p))))

projectIn : ∀ budget {Γ} → Valid Γ → (fields entries : List Field) (k : Nat) →
            Attempt (Projection Γ k entries)
projectIn budget g fields entries k = andThen (projectionsIn budget g fields entries) (λ get → get k)

project : (budget : Nat) (Γ : Context) (fields entries : List Field) (k : Nat) →
          Attempt (Projection Γ k entries)
project budget Γ fields entries k =
  andThen (Using.inspect (WithBudget.service budget) (Rules.validateContext Γ)) λ g →
  projectIn budget g fields entries k

-- Once the earlier literal projections compute, conversion carries the
-- initializer to the field type expressed with those projections.
at-projection-type : ∀ {Γ Δ σ τ v A} → Formed Γ A → Assigns Γ Δ τ →
                     (∀ i → In (env Δ) (σ i) (τ i)) →
                     Δ ⊢ v ∶ sub σ A → Δ ⊢ v ∶ sub τ A
at-projection-type {σ = σ} {τ} {A = A} (atLevel _ a) m prior typed =
  convert typed (substitute m a) (instances σ τ A prior)

-- These permutations act on already resolved input entries. The declaration
-- and its binders stay fixed.
data Order : List Field → List Field → Set where
  same : ∀ {xs} → Order xs xs
  swap : ∀ {f g xs} → Order (f ∷ g ∷ xs) (g ∷ f ∷ xs)
  under : ∀ {f xs ys} → Order xs ys → Order (f ∷ xs) (f ∷ ys)
  followedBy : ∀ {xs ys zs} → Order xs ys → Order ys zs → Order xs zs

empty-stays : ∀ {xs} → Order [] xs → [] ≡ xs
empty-stays same = refl
empty-stays (followedBy p q) with empty-stays p
... | refl = empty-stays q

-- Removing the same entry on both sides leaves a permutation of the rest.
move-entry : ∀ {k v xs ys zs} → Order xs zs → Remove k v xs ys →
             Σ (List Field) (λ ws → Σ (Remove k v zs ws) (λ _ → Order ys ws))
move-entry same p = _ , p , same
move-entry swap first = _ , skip first , same
move-entry swap (skip first) = _ , first , same
move-entry swap (skip (skip p)) = _ , skip (skip p) , swap
move-entry (under q) first = _ , first , q
move-entry (under q) (skip p) with move-entry q p
... | _ , new , rest = _ , skip new , under rest
move-entry (followedBy q s) p with move-entry q p
... | _ , mid , before with move-entry s mid
...   | _ , new , after = _ , new , followedBy before after

-- The two paths for a field may differ. Their keyed initializer is identical.
data SameValues {Γ : Context} : (T : Telescope Γ) {xs ys : List Field} →
                                Layout T xs → Layout T ys → Set where
  no-fields : SameValues end empty empty
  another : ∀ {k A} {a : Formed Γ A} {tail v xs ys zs ws}
              {p : Remove k v xs ys} {q : Remove k v zs ws} {l : Layout tail ys} {r : Layout tail ws} →
            SameValues tail l r → SameValues (bind k a tail) (entry p l) (entry q r)

reorder : ∀ {Γ xs ys} {T : Telescope Γ} (l : Layout T xs) → Order xs ys →
          Σ (Layout T ys) (SameValues T l)
reorder empty q with empty-stays q
... | refl = empty , no-fields
reorder (entry p l) q with move-entry q p
... | _ , new , residual with reorder l residual
...   | r , agrees = entry new r , another agrees

reorder-checked : ∀ {Γ Δ σ xs ys} {T : Telescope Γ} {l : Layout T xs} {r : Layout T ys} →
                  SameValues T l r → Checked Δ σ T l → Checked Δ σ T r
reorder-checked no-fields finished = finished
reorder-checked (another agrees) (checked typed tail) =
  checked typed (reorder-checked agrees tail)

reorder-slot : ∀ {Γ k σ xs ys v A} {T : Telescope Γ} {l : Layout T xs} {r : Layout T ys} →
               SameValues T l r → Slot k σ T l v A → Slot k σ T r v A
reorder-slot (another agrees) head = head
reorder-slot (another agrees) (next s) = next (reorder-slot agrees s)

module Cases where
  -- The caller has A, x : A, other : A, P : A → U 0, y : P x.
  withX = param (param nil (U 0)) (var 0)
  withOther = param withX (var 1)
  withP = param withOther (Pi (var 2) (U 0))
  Γ = param withP (App (var 0) (var 2))

  package = labelled 10 (U 0) ∷ labelled 20 (var 0) ∷
            labelled 30 (Pi (var 1) (U 0)) ∷ labelled 40 (App (var 0) (var 1)) ∷ []
  entries : Term → List Field
  entries x = labelled 40 (var 0) ∷ labelled 30 (var 1) ∷ labelled 20 x ∷ labelled 10 (var 4) ∷ []

  -- Retain the computed field type as well as the term for these controls.
  observe : ∀ {Γ k xs} → Attempt (Projection Γ k xs) → Attempt (Σ Term (λ _ → Term))
  observe invalid = invalid
  observe (stopped e) = stopped e
  observe (done p) = done (Projection.type p , Projection.value p)

  open-payload : observe (project 0 Γ package (entries (var 3)) 40) ≡
                 done (App (var 1) (var 3) , var 0)
  open-payload = refl

  wrong-item : observe (project 0 Γ package (entries (var 2)) 10) ≡ invalid
  wrong-item = refl

  absent-projection : observe (project 0 Γ package (entries (var 3)) 41) ≡ invalid
  absent-projection = refl

  duplicate : observe (project 0 Γ package (labelled 40 (var 0) ∷ entries (var 3)) 40) ≡ invalid
  duplicate = refl

  pair = labelled 10 (var 4) ∷ labelled 20 (var 5) ∷ []
  reversed-pair = labelled 20 (var 2) ∷ labelled 10 (var 3) ∷ []
  by-key : observe (project 0 Γ pair reversed-pair 10) ≡ done (var 4 , var 3)
  by-key = refl

  in-order = labelled 10 (var 3) ∷ labelled 20 (var 2) ∷ []
  same-projection : observe (project 0 Γ pair in-order 10) ≡ observe (project 0 Γ pair reversed-pair 10)
  same-projection = refl

  missing : observe (project 0 Γ pair (labelled 10 (var 3) ∷ []) 10) ≡ invalid
  missing = refl

  -- The field's result still refers to Carrier under the new function parameter.
  methods : Term → List Field
  methods result = labelled 10 (U 0) ∷ labelled 20 (Pi (U 0) result) ∷ []
  method = Lam (U 0) (var 5) (var 4)
  withMethod = labelled 20 method ∷ labelled 10 (var 4) ∷ []
  beneath-binder : observe (project 0 Γ (methods (var 1)) withMethod 20) ≡
                   done (Pi (U 0) (var 5) , method)
  beneath-binder = refl

  captured-result : observe (project 0 Γ (methods (var 0)) withMethod 20) ≡ invalid
  captured-result = refl

  alias = local Γ (U 0) (var 4)
  one = labelled 10 (var 0) ∷ []
  row = labelled 10 (var 4) ∷ []

  needs-unfolding : observe (project 0 alias one row 10) ≡ pending
  needs-unfolding = refl

  enough : observe (project 1 alias one row 10) ≡ done (var 0 , var 4)
  enough = refl

  extra-before-conversion : observe (project 0 alias one (labelled 90 (var 4) ∷ row) 10) ≡ invalid
  extra-before-conversion = refl

-- Two type fields of the prelude. The client already holds a value of the
-- designated rational type before it checks an annotation using the record.
module PreludeCarriers where
  Γ = param (param (param nil (U 0)) (U 0)) (var 0)
  int = var 2
  rat = var 1
  fraction = var 0
  types = labelled 1 (U 0) ∷ labelled 2 (U 0) ∷ []
  carriers : Term → Term → List Field
  carriers I R = labelled 1 I ∷ labelled 2 R ∷ []

  client : List Field → Attempt Term
  client fields = andThen (project 4 Γ types fields 2) λ projected →
    andThen (Using.inspect (WithBudget.service 4) (Rules.replay Γ (Projection.value projected) fraction))
            (λ _ → done fraction)

  standard : client (carriers int rat) ≡ done fraction
  standard = refl

  alias : client (carriers int (Let (U 0) rat (var 0))) ≡ done fraction
  alias = refl

  swapped-record : Cases.observe (project 4 Γ types (carriers rat int) 2) ≡ done (U 0 , int)
  swapped-record = refl

  swapped-client : client (carriers rat int) ≡ invalid
  swapped-client = refl
