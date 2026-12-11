{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module FieldSiteExchange where

open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Unit using (⊤; tt)
open import FunctionTerms using (List; []; _∷_; Nat; _≡_; refl; _∙_; cong; sym)
open import FunctionConversion using (Empty)
open import FunctionChecking using (Decide; yes; no)
open import FunctionNormalization using (absurd; natEq)

-- Field labels have been resolved and checked for duplicates. A Path is
-- relative to the enclosing declaration, whose logical identity is fixed.
data Path (K : Set) : Set where
  root : Path K
  fieldOf : Path K → K → Path K

module Fields (K Payload External : Set) (same : (a b : K) → Decide (a ≡ b)) where
  -- A local reference in the open template, or an already resolved outside value.
  data Ref : Set where
    local : Path K → Payload → Ref
    wraps : Path K → Ref → Ref
    outside : External → Ref

  data Init : Set where
    fresh : Payload → Init
    wrapAt : K → Init
    use : K → Init

  data Entry : Set where
    _:=_ : K → Init → Entry

  Scope = K → Maybe Ref

  put : K → Ref → Scope → Scope
  put k v env x with same x k
  ... | yes _ = just v
  ... | no _ = env x

  wrapRef : Path K → Maybe Ref → Maybe Ref
  wrapRef site (just v) = just (wraps site v)
  wrapRef site nothing = nothing

  resolve : Path K → K → Init → Scope → Maybe Ref
  resolve p k (fresh body) env = just (local (fieldOf p k) body)
  resolve p k (wrapAt x) env = wrapRef (fieldOf p k) (env x)
  resolve p k (use x) env = env x

  data Observation : Set where
    unbound : Observation
    result : Maybe Ref → Observation

  -- A successful run gives the final scope. Query its declared keys for the record.
  run : Path K → Scope → List Entry → K → Observation
  run p env [] x = result (env x)
  run p env ((k := i) ∷ rest) x with resolve p k i env
  ... | nothing = unbound
  ... | just v = run p (put k v env) rest x

  _≈_ : Scope → Scope → Set
  e ≈ f = ∀ x → e x ≡ f x

  put-agrees : ∀ {e f} → e ≈ f → ∀ k v → put k v e ≈ put k v f
  put-agrees agree k v x with same x k
  ... | yes _ = refl
  ... | no _ = agree x

  resolve-agrees : ∀ {e f} → e ≈ f → ∀ p k i → resolve p k i e ≡ resolve p k i f
  resolve-agrees agree p k (fresh body) = refl
  resolve-agrees agree p k (wrapAt x) = cong (wrapRef (fieldOf p k)) (agree x)
  resolve-agrees agree p k (use x) = agree x

  run-agrees : ∀ {e f} → e ≈ f → ∀ p row x → run p e row x ≡ run p f row x
  run-agrees agree p [] x = cong result (agree x)
  run-agrees {e} {f} agree p ((k := i) ∷ rest) x
    with resolve p k i e | resolve p k i f | resolve-agrees agree p k i
  ... | nothing | .nothing | refl = refl
  ... | just v | .(just v) | refl = run-agrees (put-agrees agree k v) p rest x

  noRead : Init → K → Set
  noRead (fresh body) k = ⊤
  noRead (wrapAt x) k = x ≡ k → Empty
  noRead (use x) k = x ≡ k → Empty

  unaffected : ∀ p k i other v env → noRead i other →
               resolve p k i (put other v env) ≡ resolve p k i env
  unaffected p k (fresh body) other v env independent = refl
  unaffected p k (wrapAt x) other v env independent with same x other
  ... | yes eq = absurd (independent eq)
  ... | no _ = refl
  unaffected p k (use x) other v env independent with same x other
  ... | yes eq = absurd (independent eq)
  ... | no _ = refl

  hit : ∀ x k v env → x ≡ k → put k v env x ≡ just v
  hit x k v env eq with same x k
  ... | yes _ = refl
  ... | no miss = absurd (miss eq)

  miss : ∀ x k v env → (x ≡ k → Empty) → put k v env x ≡ env x
  miss x k v env different with same x k
  ... | yes eq = absurd (different eq)
  ... | no _ = refl

  snoc : List Entry → Entry → List Entry
  snoc [] e = e ∷ []
  snoc (a ∷ rest) e = a ∷ snoc rest e

  append-fresh : ∀ p env row k body x → (x ≡ k → Empty) →
    run p env (snoc row (k := fresh body)) x ≡ run p env row x
  append-fresh p env [] k body x different =
    cong result (miss x k (local (fieldOf p k) body) env different)
  append-fresh p env ((l := i) ∷ rest) k body x different with resolve p l i env
  ... | nothing = refl
  ... | just v = append-fresh p (put l v env) rest k body x different

  commute : ∀ k l a b env → (k ≡ l → Empty) →
            put l b (put k a env) ≈ put k a (put l b env)
  commute k l a b env distinct x with same x k | same x l
  ... | yes refl | yes eq = absurd (distinct eq)
  ... | yes eq | no _ = hit x k a env eq
  ... | no _ | yes eq = sym (hit x l b env eq)
  ... | no nk | no nl = miss x k a env nk ∙ sym (miss x l b env nl)

  swap : ∀ p env k l i j a b → (k ≡ l → Empty) → noRead i l → noRead j k →
         resolve p k i env ≡ just a → resolve p l j env ≡ just b → ∀ rest x →
         run p env ((k := i) ∷ (l := j) ∷ rest) x ≡
         run p env ((l := j) ∷ (k := i) ∷ rest) x
  swap p env k l i j a b different independent-i independent-j first second rest x
    rewrite first | second | unaffected p l j k a env independent-j ∙ second
                           | unaffected p k i l b env independent-i ∙ first =
      run-agrees (commute k l a b env different) p rest x

-- Each example initializer introduces at most one site. Its normalized
-- payload is a closed shape or a fixed wrapper over a resolved type.
data Key : Set where
  at : Nat → Nat → Path Nat → Nat → Key
  over : Nat → Nat → Path Nat → Key → Key

module Cases where
  open Fields Nat Nat Key natEq
  empty : Scope
  empty _ = nothing

  left right alias : Nat
  left = 1
  right = 2
  alias = 3

  before after : List Entry
  before = (left := fresh 0) ∷ (right := fresh 0) ∷ (alias := use left) ∷ []
  after  = (right := fresh 0) ∷ (left := fresh 0) ∷ (alias := use left) ∷ []

  reordered : ∀ x → run root empty before x ≡ run root empty after x
  reordered = swap root empty left right (fresh 0) (fresh 0) _ _ (λ ()) tt tt
                   refl refl ((alias := use left) ∷ [])

  forwarded : run root empty after alias ≡ result (just (local (fieldOf root left) 0))
  forwarded = refl

  siblings : run root empty before left ≡ run root empty after right → Empty
  siblings ()

  nested : ∀ k → local (fieldOf (fieldOf root left) k) 0 ≡
                 local (fieldOf (fieldOf root right) k) 0 → Empty
  nested k ()

  rebound : List Entry
  rebound = (alias := use left) ∷ (left := fresh 0) ∷ []

  outerKey = at 2 7 root 0

  earlier-outer : run root (put left (outside outerKey) empty) rebound alias ≡ result (just (outside outerKey))
  earlier-outer = refl

  later-inner : run root (put left (outside outerKey) empty)
                    ((left := fresh 0) ∷ (alias := use left) ∷ []) alias ≡
                result (just (local (fieldOf root left) 0))
  later-inner = refl

  missing-outer : run root empty rebound alias ≡ unbound
  missing-outer = refl

module Published where
  open Fields Nat Nat Key natEq
  open Cases

  -- The enclosing declaration has the stable anchor 7 in each unit.
  finish : Nat → Ref → Key
  finish u (local site body) = at u 7 site body
  finish u (wraps site dependency) = over u 7 site (finish u dependency)
  finish u (outside key) = key

  matches : Nat → Nat → Bool
  matches x k with natEq x k
  ... | yes _ = true
  ... | no _ = false

  _or_ : Bool → Bool → Bool
  true or b = true
  false or b = b

  declared : Nat → List Entry → Bool
  declared x [] = false
  declared x ((k := i) ∷ rest) = matches x k or declared x rest

  publish : Nat → Bool → Observation → Maybe Key
  publish u true (result (just v)) = just (finish u v)
  publish _ _ _ = nothing

  project : Nat → Scope → List Entry → Nat → Maybe Key
  project u env row x = publish u (declared x row) (run root env row x)

  appended-keys : ∀ row k i x → (x ≡ k → Empty) →
    declared x (snoc row (k := i)) ≡ declared x row
  appended-keys [] k i x different with natEq x k
  ... | yes eq = absurd (different eq)
  ... | no _ = refl
  appended-keys ((l := a) ∷ rest) k i x different =
    cong (λ b → matches x l or b) (appended-keys rest k i x different)

  appended-export : ∀ u env row k body x → (x ≡ k → Empty) →
    project u env (snoc row (k := fresh body)) x ≡ project u env row x
  appended-export u env row k body x different
    rewrite appended-keys row k (fresh body) x different | append-fresh root env row k body x different = refl

  fromA = project 3 empty

  public-set : ∀ x → declared x before ≡ declared x after
  public-set x with matches x left | matches x right
  ... | true | true = refl
  ... | true | false = refl
  ... | false | b = refl

  same-published-key : ∀ x → fromA before x ≡ fromA after x
  same-published-key x rewrite public-set x | reordered x = refl

  crossed-client : fromA before left ≡ fromA after right → Empty
  crossed-client ()

  alias-keeps-key : fromA before left ≡ fromA after alias
  alias-keeps-key = refl

  edited = (left := fresh 0) ∷ (right := fresh 1) ∷ (alias := use left) ∷ []

  independent-edit : fromA before left ≡ fromA edited left
  independent-edit = refl

  alias-after-edit : fromA before alias ≡ fromA edited alias
  alias-after-edit = refl

  changed-body : fromA before right ≡ fromA edited right → Empty
  changed-body ()

  -- A wrapper whose payload mentions right follows the resolved dependency.
  dependent : Nat → List Entry
  dependent n = (right := fresh n) ∷ (left := wrapAt right) ∷ []

  changed-input : fromA (dependent 0) left ≡ fromA (dependent 1) left → Empty
  changed-input ()

  through-alias : ∀ n → fromA (dependent n) left ≡
    fromA ((right := fresh n) ∷ (alias := use right) ∷ (left := wrapAt alias) ∷ []) left
  through-alias n = refl

  imported = at 2 7 (fieldOf root right) 0
  mixed = (left := fresh 0) ∷ (alias := use 8) ∷ []
  fromUnit = λ u key → project u (put 8 (outside key) empty) mixed

  distinct-producers : ∀ key → fromUnit 3 key left ≡ fromUnit 4 key left → Empty
  distinct-producers key ()

  independent-import : ∀ u old new → fromUnit u old left ≡ fromUnit u new left
  independent-import u old new = refl

  forwarded-import : ∀ u → fromUnit u imported alias ≡ project 2 empty before right
  forwarded-import u = refl

  private-input : ∀ u key → fromUnit u key 8 ≡ nothing
  private-input u key = refl
