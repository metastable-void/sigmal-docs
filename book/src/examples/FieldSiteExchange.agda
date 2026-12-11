{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module FieldSiteExchange where

open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Unit using (⊤; tt)
open import FunctionTerms using (List; []; _∷_; Nat; _≡_; refl; _∙_; cong; sym)
open import FunctionConversion using (Empty)
open import FunctionChecking using (Decide; yes; no)
open import FunctionNormalization using (absurd; natEq)

-- Field labels have been resolved and checked for duplicates. A Path is
-- relative to the enclosing declaration, whose logical identity is fixed.
module Fields (K Payload External : Set) (same : (a b : K) → Decide (a ≡ b)) where
  data Path : Set where
    root : Path
    fieldOf : Path → K → Path

  -- A local reference in the open template, or an already resolved outside value.
  data Ref : Set where
    local : Path → Payload → Ref
    outside : External → Ref

  data Init : Set where
    fresh : Payload → Init
    use : K → Init

  data Entry : Set where
    _:=_ : K → Init → Entry

  Scope = K → Maybe Ref

  put : K → Ref → Scope → Scope
  put k v env x with same x k
  ... | yes _ = just v
  ... | no _ = env x

  resolve : Path → K → Init → Scope → Maybe Ref
  resolve p k (fresh body) env = just (local (fieldOf p k) body)
  resolve p k (use x) env = env x

  data Observation : Set where
    unbound : Observation
    result : Maybe Ref → Observation

  -- A successful run gives the final scope. Query its declared keys for the record.
  run : Path → Scope → List Entry → K → Observation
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
  resolve-agrees agree p k (use x) = agree x

  run-agrees : ∀ {e f} → e ≈ f → ∀ p row x → run p e row x ≡ run p f row x
  run-agrees agree p [] x = cong result (agree x)
  run-agrees {e} {f} agree p ((k := i) ∷ rest) x
    with resolve p k i e | resolve p k i f | resolve-agrees agree p k i
  ... | nothing | .nothing | refl = refl
  ... | just v | .(just v) | refl = run-agrees (put-agrees agree k v) p rest x

  noRead : Init → K → Set
  noRead (fresh body) k = ⊤
  noRead (use x) k = x ≡ k → Empty

  unaffected : ∀ p k i other v env → noRead i other →
               resolve p k i (put other v env) ≡ resolve p k i env
  unaffected p k (fresh body) other v env independent = refl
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

module Cases where
  open Fields Nat Nat Nat natEq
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

  earlier-outer : run root (put left (outside 7) empty) rebound alias ≡ result (just (outside 7))
  earlier-outer = refl

  later-inner : run root (put left (outside 7) empty)
                    ((left := fresh 0) ∷ (alias := use left) ∷ []) alias ≡
                result (just (local (fieldOf root left) 0))
  later-inner = refl

  missing-outer : run root empty rebound alias ≡ unbound
  missing-outer = refl

-- The two readers agree on the logical unit, owner and three public keys.
-- For this schema we can materialize the normalized owner in key order.
module Published where
  open Fields Nat Nat Nat natEq
  open Cases

  data Template : Set where
    rowOf : Ref → Ref → Ref → Template

  data Key : Set where
    at : Nat → Nat → Template → Path → Key
    inherited : Nat → Key

  finish : Template → Ref → Key
  finish body (local site _) = at 3 7 body site
  finish body (outside id) = inherited id

  data Layout : List Entry → Set where
    lr : ∀ {i j a} → Layout ((left := i) ∷ (right := j) ∷ (alias := a) ∷ [])
    rl : ∀ {i j a} → Layout ((right := j) ∷ (left := i) ∷ (alias := a) ∷ [])

  data Column : Set where
    first second forwardedKey : Column

  get : Column → Template → Ref
  get first (rowOf l r a) = l
  get second (rowOf l r a) = r
  get forwardedKey (rowOf l r a) = a

  project : ∀ env row → Layout row → Column → Maybe Key
  project env row layout x with run root env row left | run root env row right | run root env row alias
  ... | result (just l) | result (just r) | result (just a) =
    let body = rowOf l r a in just (finish body (get x body))
  ... | _ | _ | _ = nothing

  same-published-key : ∀ x → project empty before lr x ≡ project empty after rl x
  same-published-key x = refl

  crossed-client : project empty before lr first ≡ project empty after rl second → Empty
  crossed-client ()

  alias-keeps-key : project empty before lr first ≡ project empty after rl forwardedKey
  alias-keeps-key = refl

  changed-body : let changed = (left := fresh 1) ∷ (right := fresh 0) ∷ (alias := use left) ∷ []
                 in project empty before lr first ≡ project empty changed lr first → Empty
  changed-body ()

  imported-alias : let row = (left := fresh 0) ∷ (right := fresh 0) ∷ (alias := use 4) ∷ []
                   in project (put 4 (outside 19) empty) row lr forwardedKey ≡ just (inherited 19)
  imported-alias = refl
