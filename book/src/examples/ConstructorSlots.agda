{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ConstructorSlots where

open import Agda.Builtin.Nat using (_+_; _==_)
open import Agda.Builtin.Maybe using (just; nothing)
open import Agda.Builtin.Bool using (true; false)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import FunctionTerms
open import FunctionBinders using (Header; signature)
open import FunctionConversion using (Empty; Both; both)
open import FunctionTyping using (Assigns; _⊢_∶_; Renames; param; Lookup; hereP; skipP)
open import FunctionChecking using (Decide; yes; no)
open import FunctionNormalization using (absurd)
open import LocalUnfolding using (plusZero; plusSuccessor)
open import ConstructorExport using (raiseBy; arity)
open import FamilyConstructors using (ready; family; invalid; unfinished; unavailable; _>>=_)
import FamilyConstructors as C
import FamilyBranches as B
import InterfaceSubstitution as I
import IndexedChildren as H
import KeyedElimination as E

module Using {S : Set} (same : (x y : S) → Decide (x ≡ y)) where
  open E.Using same
  open D using (Named; keyed)
  open D.Using (λ x y → K.answer (K.equal x y))
    using (find; length; collect; coreTable; tableFor; headers; bindConstructors; outerImages)

  -- A successful collection adds a fresh key at every step.
  data Built : List (Named Header) → List Term → List (Named Term) → List (Named Term) → Set where
    done : ∀ {acc} → Built [] [] acc acc
    add : ∀ {k h t cs ts acc table} → find k acc 0 ≡ nothing →
          Built cs ts (keyed k t ∷ acc) table → Built (keyed k h ∷ cs) (t ∷ ts) acc table

  built : ∀ cs ts acc {out} → collect cs ts acc ≡ ready out → Built cs ts acc out
  built [] [] acc refl = done
  built [] (_ ∷ _) acc ()
  built (keyed _ _ ∷ _) [] acc ()
  built (keyed k h ∷ cs) (t ∷ ts) acc e with find k acc 0 in eq
  ... | nothing = add eq (built cs ts (keyed k t ∷ acc) e)
  ... | just _ = absurd (bad e)
    where
      bad : ∀ {xs : List (Named Term)} → invalid ≡ ready xs → Empty
      bad ()

  -- Check the same position against both lookup and the context that binds the table.
  record Slot (k : Key) (T : Term) (i : Nat) (table : List (Named Term)) : Set where
    constructor slot
    field
      selected : ∀ n → find k table n ≡ just (i + n , T)
      bound : ∀ Γ → Lookup (bindConstructors Γ table) i (raiseBy (length table) T)
  open Slot

  newest : ∀ k T acc → Slot k T 0 (keyed k T ∷ acc)
  selected (newest k T acc) n with K.equal k k
  ... | yes _ = refl
  ... | no bad = absurd (bad refl)
  bound (newest k T acc) Γ = hereP

  apart : ∀ {k t i j acc} → Slot k t i acc → find j acc 0 ≡ nothing → k ≡ j → Empty
  apart s eq refl with sym eq ∙ selected s 0
  ... | ()

  shift : ∀ {k t i j acc} v → Slot k t i acc → find j acc 0 ≡ nothing →
          Slot k t (suc i) (keyed j v ∷ acc)
  selected (shift {k} {i = i} {j} v s e) n with K.equal k j
  ... | yes q = absurd (apart s e q)
  ... | no _ rewrite sym (plusSuccessor i n) = selected s (suc n)
  bound (shift v s e) Γ = skipP (bound s Γ)

  carry : ∀ {cs ts acc out k t i} → Built cs ts acc out → Slot k t i acc →
          Slot k t (length cs + i) out
  carry done s = s
  carry {i = i} (add {t = t} {cs} fresh b) s with carry b (shift t s fresh)
  ... | r rewrite plusSuccessor (length cs) i = r

  data Positions (out : List (Named Term)) : List (Named Header) → List Term → Set where
    none-here : Positions out [] []
    located : ∀ {k h t cs ts} → Slot k t (length cs) out → Positions out cs ts →
              Positions out (keyed k h ∷ cs) (t ∷ ts)

  positions : ∀ {cs ts acc out} → Built cs ts acc out → Positions out cs ts
  positions done = none-here
  positions (add {cs = cs} fresh b) with carry b (newest _ _ _)
  ... | s rewrite plusZero (length cs) = located s (positions b)

  -- An earlier constructor sits behind every later one and the client's locals.
  expected : List (Named Header) → Nat → List Term → List Term → List Term
  expected [] n ps tail = tail
  expected (_ ∷ cs) n ps tail = expected cs n ps (H.apps (var (n + length cs)) ps ∷ tail)

  exact : ∀ {cs ts out} → Positions out cs ts → ∀ n ps tail →
          references cs out n ps tail ≡ ready (expected cs n ps tail)
  exact none-here n ps tail = refl
  exact (located {cs = cs} s rest) n ps tail rewrite selected s 0 | plusZero (length cs) =
    exact rest n ps _

  -- A constructor already in the accumulator cannot occur again in the suffix.
  data Absent (k : Key) : List (Named Term) → Set where
    empty : Absent k []
    away : ∀ {j t xs} → (k ≡ j → Empty) → Absent k xs → Absent k (keyed j t ∷ xs)

  put-back : ∀ {k j t xs ys} → Remove (keyed j t) xs ys → (k ≡ j → Empty) →
             Absent k ys → Absent k xs
  put-back first neq a = away neq a
  put-back (skip p) neq (away e a) = away e (put-back p neq a)

  absent : ∀ {cs ts acc out k t i xs} → Built cs ts acc out → Slot k t i acc →
           Ordered cs xs → Absent k xs
  absent done _ none = empty
  absent (add {t = u} fresh b) s (next p a) =
    put-back p (apart s fresh) (absent b (shift u s fresh) a)

  -- Recover the reflexive comparison from decidable key equality without assuming K.
  private
    choose : ∀ {k j : Key} → k ≡ j → k ≡ j
    choose {k} {j} p with K.equal k j
    ... | yes q = q
    ... | no neq = absurd (neq p)

    constant-choice : ∀ {k j : Key} (p q : k ≡ j) → choose p ≡ choose q
    constant-choice {k} {j} p q with K.equal k j
    ... | yes _ = refl
    ... | no neq = absurd (neq p)

    cancel : ∀ {k j : Key} (p : k ≡ j) → sym p ∙ p ≡ refl
    cancel refl = refl

    recover : ∀ {k j : Key} (p : k ≡ j) → sym (choose {k} refl) ∙ choose p ≡ p
    recover refl = cancel (choose refl)

    same-key : ∀ k → K.equal k k ≡ yes refl
    same-key k with K.equal k k
    ... | yes p = cong yes (sym (recover p) ∙
      (cong (λ q → sym (choose refl) ∙ q) (constant-choice p refl) ∙ recover refl))
    ... | no neq = absurd (neq refl)

  finds : ∀ {k t xs ys} (p : Remove (keyed k t) xs ys) → Absent k ys →
          extract k xs ≡ ready (t , ys , p)
  finds {k} first a rewrite same-key k = refl
  finds {k} (skip p) (away {j} neq a) with K.equal k j
  ... | yes eq = absurd (neq eq)
  ... | no _ rewrite finds p a = refl

  complete : ∀ {cs ts acc out xs} → Built cs ts acc out → (o : Ordered cs xs) →
             align cs xs ≡ ready o
  complete done none = refl
  complete (add fresh b) (next p o)
    rewrite finds p (absent b (newest _ _ _) o) | complete b o = refl

  -- Count from the newest constructor, even when two entries share a signature.
  data At (k : Key) (c : Header) : List (Named Header) → Nat → Set where
    head : ∀ {cs} → At k c (keyed k c ∷ cs) (length cs)
    later : ∀ {f cs i} → At k c cs i → At k c (f ∷ cs) i

  private
    end-slot : ∀ cs → B.offset (headers cs) 0 ≡ length cs
    end-slot cs = count cs 0 ∙ plusZero (length cs)
      where
        count : ∀ ds i → B.offset (headers ds) i ≡ length ds + i
        count [] i = refl
        count (keyed k h ∷ ds) i = count ds (suc i) ∙ plusSuccessor (length ds) i

    after : ∀ cs n ps tail i → I.images (expected cs n ps tail) (length cs + i) ≡ I.images tail i
    after [] n ps tail i = refl
    after (_ ∷ cs) n ps tail i with after cs n ps (H.apps (var (n + length cs)) ps ∷ tail) (suc i)
    ... | e rewrite plusSuccessor (length cs) i = e

    more : ∀ n T → raiseBy n (ren suc T) ≡ ren suc (raiseBy n T)
    more zero T = refl
    more (suc n) T = cong (ren suc) (more n T)

  abstract-slot : ∀ {cs k c i} → At k c cs i → ∀ Γ ρ →
    Lookup (B.extend Γ ρ (headers cs)) i (ren (B.past (headers cs) ρ) (signature c))
  abstract-slot {c = c} (head {cs}) Γ ρ with
    Renames.position (B.many {Δ = param Γ (ren ρ (signature c))} (headers cs) (B.up ρ) B.identity) hereP
  ... | hit rewrite end-slot cs
        | renRen (B.past (headers cs) B.idR) suc (B.past (headers cs) suc) (λ _ → refl) (ren ρ (signature c))
        | renRen (B.past (headers cs) suc) ρ (B.past (headers cs) (B.up ρ)) (λ _ → refl) (signature c) = hit
  abstract-slot (later {keyed _ h} a) Γ ρ = abstract-slot a (param Γ (ren ρ (signature h))) (B.up ρ)

  under-locals : ∀ {Γ i A} locals → Lookup Γ i A →
    Lookup (E.extend Γ locals) (length locals + i) (raiseBy (length locals) A)
  under-locals [] t = t
  under-locals {i = i} {A} (a ∷ rest) t with under-locals rest (skipP {A = a} t)
  ... | r rewrite plusSuccessor (length rest) i | more (length rest) A = r

  image : ∀ {cs k c i} → At k c cs i → ∀ n ps tail →
    I.images (expected cs n ps tail) i ≡ H.apps (var (n + i)) ps
  image (head {cs}) n ps tail with after cs n ps (H.apps (var (n + length cs)) ps ∷ tail) 0
  ... | e rewrite plusZero (length cs) = e
  image (later {cs = cs} a) n ps tail = image a n ps (H.apps (var (n + length cs)) ps ∷ tail)

  module Evidence {fuel Γ h p cs j} (f : Replay.Family fuel Γ h p cs j) where
    open Replay fuel Γ h p cs j
    open Family f
    q = R.Checked.layout proof
    ts = C.mapList (λ c → C.abstractParameters q (signature c)) (headers cs)

    private
      valid : ∀ ds types {i} → tableFor h ds (family p types) ≡ ready i →
              Built ds types [] (entries i)
      valid ds types e with collect ds types [] in eq
      valid ds types () | invalid
      valid ds types () | unavailable
      valid ds types () | unfinished
      valid ds types refl | ready xs = built ds types [] eq

      core : ∀ ds types {i} → coreTable h ds (family p types) ≡ ready i →
             Built ds types [] (entries i)
      core [] types e with p == arity h
      core [] types () | false
      core [] types e | true = valid [] types e
      core ds@(_ ∷ _) types e = valid ds types e

    collection : Built cs ts [] table
    collection = core cs ts keys

    slots : Positions table cs ts
    slots = positions collection

    specialized : ∀ locals ps → mapping locals ps ≡
                  ready (expected cs (length locals) ps
                    (E.prepend ps (outerImages self (length locals + length table))))
    specialized locals ps = exact slots (length locals) ps _

    aligned : ∀ {xs ys} (o : Ordered cs xs) → Order xs ys →
              (align cs ys >>= λ r → ready (arguments r)) ≡ ready (arguments o)
    aligned o perm with reorder o perm
    ... | r , eq rewrite complete collection r = cong ready (sym eq)

  private
    slot-at : ∀ {p cs k c i table} (q : C.Prefix p) → At k c cs i →
      Positions table cs (C.mapList (λ h → C.abstractParameters q (signature h)) (headers cs)) →
      Slot k (C.abstractParameters q (signature c)) i table
    slot-at q head (located s _) = s
    slot-at q (later {keyed _ _} a) (located _ rest) = slot-at q a rest

    values-agree : ∀ {xs ys : List Term} → ready xs ≡ ready ys → xs ≡ ys
    values-agree refl = refl

  -- The image at the constructor's own position is its exported callable
  -- applied to the actual parameters, even if a sibling has the same type.
  module Actual {fuel Γ h p cs j locals ps} (a : Replay.Client.Instance fuel Γ h p cs j locals ps)
                {k c i} (pos : At k c cs i) where
    open Replay fuel Γ h p cs j
    open Client locals ps
    f = Instance.family a
    open Evidence f
    open Family f using (proof; table; self)
    open Instance a using (σ; Δ; values; applied; resolved)
    constructor-slot = slot-at q pos slots
    T = C.abstractParameters q (signature c)
    n = length locals

    callable : Lookup Δ (n + i) (raiseBy n (raiseBy (length table) T))
    callable = under-locals locals (bound constructor-slot self)

    at-slot : σ i ≡ H.apps (var (n + i)) ps
    at-slot = cong (λ vs → I.images vs i) (values-agree (sym resolved ∙ specialized locals ps)) ∙
              image pos n ps _

    specialized-type : Δ ⊢ H.apps (var (n + i)) ps ∶
                       sub σ (ren (B.past (headers cs) B.idR) (signature c))
    specialized-type with Assigns.typed applied (abstract-slot pos (R.Checked.A.base proof) B.idR)
    ... | t rewrite at-slot = t

  private
    pass : ∀ {X Y : Set} (r : C.Result X) {f : X → C.Result Y} {b} →
           (r >>= f) ≡ ready b → Σ X (λ a → Both (r ≡ ready a) (f a ≡ ready b))
    pass (ready a) e = a , both refl e
    pass invalid ()
    pass unavailable ()
    pass unfinished ()

  module Calls (fuel : Nat) (Γ : FunctionTyping.Context) (h : Header) (p : Nat)
               (cs : List (Named Header)) (j : Nat) (locals ps : List Term)
               (M : Term) (ix : List Term) (v : Term) where
    open Replay fuel Γ h p cs j
    open Client locals ps
    open Call M ix v

    output : ∀ {xs} → Application xs → Term
    output a = term (arguments (Application.order a))

    move : ∀ i {xs ys v} → inspect i xs ≡ ready v → xs ≡ ys →
           Σ _ (λ w → inspect i ys ≡ ready w)
    move i eq refl = _ , eq

    -- The proof paths may change. The application returned by the checker stays fixed.
    exchange : ∀ {xs ys} {a : Application xs} → check xs ≡ ready a → Order xs ys →
               Σ (Application ys) (λ b → Both (check ys ≡ ready b) (output a ≡ output b))
    exchange {xs} {ys} e perm with pass prepare e
    ... | f , both pr e₁ with pass (align cs xs) e₁
    ... | o , both al e₂ with pass (instantiate f) e₂
    ... | i , both ins e₃ with pass (inspect i (arguments o)) e₃
    ... | both n t , both verified refl with reorder o perm
    ... | r , agree with move i verified agree
    ... | both m u , valid rewrite pr | complete (Evidence.collection f) r | ins | valid =
      application i m r u , both refl (cong term agree)
