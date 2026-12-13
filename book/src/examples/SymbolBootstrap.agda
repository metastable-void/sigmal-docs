{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module SymbolBootstrap where

open import FunctionTerms using (Nat; zero; suc; List; _≡_; refl; cong; sym; _∙_)
open import ClosedSymbols using (Key; text; natural; bytes; local; replay)
open import RecordFieldComparison using (Result; done)
open import SequenceLiterals using (Scalar)
open import OptionWire using (Byte)

-- Nat in Key is a raw count. The branded family below comes later.
module Public (Site : Set) (n t b : Site) where
  Sym = Key Site

  data Count (brand : Sym) : Set where
    start : Count brand
    next : Count brand → Count brand

  data Box (brand : Sym) (A : Set) : Set where
    wrap : A → Box brand A

  Number = Count (local n)
  Text = Box (local t) (List Scalar)
  ByteString = Box (local b) (List Byte)

  lower : Number → Nat
  lower start = zero
  lower (next k) = suc (lower k)

  raise : Nat → Number
  raise zero = start
  raise (suc k) = next (raise k)

  restore : ∀ k → raise (lower k) ≡ k
  restore start = refl
  restore (next k) = cong next (restore k)

  count : ∀ k → lower (raise k) ≡ k
  count zero = refl
  count (suc k) = cong suc (count k)

  -- A description of the input to each operation, after site resolution.
  data Input : Set where
    fromText : Text → Input
    fromNat : Number → Input
    fromBytes : ByteString → Input
    fromSite : Site → Input

  key : Input → Sym
  key (fromText (wrap xs)) = text xs
  key (fromNat k) = natural (lower k)
  key (fromBytes (wrap xs)) = bytes xs
  key (fromSite s) = local s

  recover : Sym → Input
  recover (text xs) = fromText (wrap xs)
  recover (natural k) = fromNat (raise k)
  recover (bytes xs) = fromBytes (wrap xs)
  recover (local s) = fromSite s

  exact : ∀ i → recover (key i) ≡ i
  exact (fromText (wrap xs)) = refl
  exact (fromNat k) = cong fromNat (restore k)
  exact (fromBytes (wrap xs)) = refl
  exact (fromSite s) = refl

  complete : ∀ s → key (recover s) ≡ s
  complete (text xs) = refl
  complete (natural k) = cong natural (count k)
  complete (bytes xs) = refl
  complete (local s) = refl

  injective : ∀ {i j} → key i ≡ key j → i ≡ j
  injective {i} {j} e = sym (exact i) ∙ (cong recover e ∙ exact j)

module Paths where
  open import LocalSiteReplay using (Anchor; first; second; shared; Slot; encode; decode;
                                      swapped; exchange; roundtrip; undo; exports; Void; module Owner)
  open Owner Nat Nat Anchor
  module Producer = Declaration 3 7
  shape = Producer.template (λ k → k) exports

  -- The second path reorders the slots, keeping the producer's template.
  origin : Nat → Anchor → Origin
  origin u k = at u 7 shape k

  via : Nat → (Slot → Anchor) → Slot → Result Void Origin
  via u resolve r = done (origin u (resolve r))

  open Public Origin (origin 3 first) (origin 3 second) (origin 3 shared)

  left right : Anchor → Result Void Sym
  left k = replay (via 3 decode) (local (encode k))
  right k = replay (via 3 swapped) (local (encode (exchange k)))

  leftKey : ∀ k → left k ≡ done (key (fromSite (origin 3 k)))
  leftKey k rewrite roundtrip k = refl

  rightKey : ∀ k → right k ≡ done (key (fromSite (origin 3 k)))
  rightKey k rewrite roundtrip (exchange k) | undo k = refl

  diamond : ∀ k → left k ≡ right k
  diamond k = leftKey k ∙ sym (rightKey k)

  -- Switching only the decoder is bijective but points to a different binder.
  wrongBrand : replay (via 3 swapped) (local (encode first)) ≡ left first → Void
  wrongBrand ()

  copiedUnit : ∀ k → replay (via 4 decode) (local (encode k)) ≡ left k → Void
  copiedUnit k ()

  two : key (fromNat (next (next start))) ≡ natural 2
  two = refl

-- One transparent owner with pair and brand values. A route selects an
-- occurrence in the checked producer. The selected key retains its origin.
module Occurrences where
  open import LocalSiteReplay using (Value; brand; pair; Anchor; first; second; shared;
                                      Slot; s0; s1; s2; module Owner;
                                      encode; exchange; exports; eval; empty; Void)
  open import RecordFieldComparison using (invalid; stopped; andThen; decision)
  open import FunctionChecking using (Decide; yes; no; Judgment; incomplete)
  open import ClosedSymbols using (doneValue)
  open Owner Nat Nat Anchor

  data Route : Set where
    here : Route
    left right : Route → Route

  pick : ∀ {K} → Value K → Route → Result Slot K
  pick (brand k) here = done k
  pick (pair a b) (left p) = pick a p
  pick (pair a b) (right p) = pick b p
  pick _ _ = invalid

  -- A table cannot refer to an absent binder by choosing a different occurrence.
  absent : ∀ p → pick (pair (brand first) (brand first)) p ≡ done second → Void
  absent here ()
  absent (left here) ()
  absent (left (left _)) ()
  absent (left (right _)) ()
  absent (right here) ()
  absent (right (left _)) ()
  absent (right (right _)) ()

  Table = Slot → Result Slot Route

  load : ∀ {K} → Value K → Table → Slot → Result Slot K
  load src table r = andThen (table r) (pick src)

  read : ∀ {K} → (Slot → Result Slot K) → Value Slot → Result Slot (Value K)
  read resolve (brand r) = andThen (resolve r) λ k → done (brand k)
  read resolve (pair a b) = andThen (read resolve a) λ l →
    andThen (read resolve b) λ r → done (pair l r)

  -- A retry may fill any unavailable entry. It must preserve definitive answers.
  data Extends {K : Set} : Result Slot K → Result Slot K → Set where
    fixed : ∀ {a} → Extends a a
    retry : ∀ {r b} → Extends (stopped r) b

  bindMore : ∀ {A B} {a b : Result Slot A} {f g : A → Result Slot B} →
             Extends a b → (∀ x → Extends (f x) (g x)) →
             Extends (andThen a f) (andThen b g)
  bindMore {a = done x} fixed next = next x
  bindMore {a = invalid} fixed next = fixed
  bindMore {a = stopped _} fixed next = fixed
  bindMore retry next = retry

  stable : ∀ {K} (src : Value K) {t u : Table} → (∀ r → Extends (t r) (u r)) →
           ∀ v → Extends (read (load src t) v) (read (load src u) v)
  stable src more (brand r) = bindMore (bindMore (more r) (λ p → fixed)) (λ k → fixed)
  stable src more (pair a b) =
    bindMore (stable src more a) λ l → bindMore (stable src more b) λ r → fixed

  same : (x y : Anchor) → Decide (x ≡ y)
  same first first = yes refl
  same first second = no λ ()
  same first shared = no λ ()
  same second first = no λ ()
  same second second = yes refl
  same second shared = no λ ()
  same shared first = no λ ()
  same shared second = no λ ()
  same shared shared = yes refl

  sameTree : (s t : Value Anchor) → Decide (s ≡ t)
  sameTree (brand a) (brand b) with same a b
  ... | yes refl = yes refl
  ... | no diff = no λ { refl → diff refl }
  sameTree (pair a b) (pair x y) with sameTree a x | sameTree b y
  ... | yes refl | yes refl = yes refl
  ... | no diff | _ = no λ { refl → diff refl }
  ... | yes _ | no diff = no λ { refl → diff refl }
  sameTree (brand _) (pair _ _) = no λ ()
  sameTree (pair _ _) (brand _) = no λ ()

  -- Compare within the pinned owner, before filling in its completed origins.
  verify : (src : Value Anchor) (table : Table) (v : Value Slot) →
           Judgment Slot (read (load src table) v ≡ done src)
  verify src table v with read (load src table) v
  ... | invalid = no λ ()
  ... | stopped r = incomplete r
  ... | done a with sameTree a src
  ...   | yes p = yes (cong done p)
  ...   | no diff = no λ q → diff (doneValue q)

  -- Decoding under the same table commutes with completing every producer key.
  module Transport (src : Value Anchor) (table : Table) (f : Anchor → Origin) where
    selected : ∀ t p {k} → pick t p ≡ done k → pick (fill f t) p ≡ done (f k)
    selected (brand k) here refl = refl
    selected (pair a b) (left p) eq = selected a p eq
    selected (pair a b) (right p) eq = selected b p eq

    loaded : ∀ r {k} → load src table r ≡ done k → load (fill f src) table r ≡ done (f k)
    loaded r with table r
    ... | invalid = λ ()
    ... | stopped _ = λ ()
    ... | done p = selected src p

    decoded : ∀ v {t} → read (load src table) v ≡ done t →
              read (load (fill f src) table) v ≡ done (fill f t)
    decoded (brand r) with load src table r in ok
    ... | invalid = λ ()
    ... | stopped _ = λ ()
    ... | done k rewrite loaded r ok = λ { refl → refl }
    decoded (pair a b) with read (load src table) a in l
    ... | invalid = λ ()
    ... | stopped _ = λ ()
    ... | done x with read (load src table) b in r
    ...   | invalid = λ ()
    ...   | stopped _ = λ ()
    ...   | done y rewrite decoded a l | decoded b r = λ { refl → refl }

  completeKeys : ∀ u d src table v → read (load src table) v ≡ done src →
                 let expected = Declaration.finish u d src
                 in read (load expected table) v ≡ done expected
  completeKeys u d src table v = Transport.decoded src table (at u d src) v

  open Paths using (shape; module Producer; origin)

  original renamed : Value Slot
  original = eval encode empty exports
  renamed = eval (λ k → encode (exchange k)) empty exports

  direct other : Table
  direct s2 = done (left (left here))
  direct s1 = done (right (left here))
  direct s0 = done (right (right here))
  other s2 = done (left (right here))
  other s1 = direct s0
  other s0 = direct s1

  checked : decision (verify shape direct original) ≡ done refl
  checked = refl

  checkedAgain : decision (verify shape other renamed) ≡ done refl
  checkedAgain = refl

  decoderAlone : decision (verify shape other original) ≡ invalid
  decoderAlone = refl

  collapsed : decision (verify shape direct
    (pair (pair (brand s2) (brand s2)) (pair (brand s1) (brand s1)))) ≡ invalid
  collapsed = refl

  -- The two routes reach different occurrences of the same introduction.
  fromClient : Table → Slot → Result Slot (Key Origin)
  fromClient table r = replay (load (Producer.finish shape) table) (local r)

  sharedKey : fromClient direct s2 ≡ done (local (origin 3 shared))
  sharedKey = refl

  sameKey : fromClient direct s2 ≡ fromClient other s2
  sameKey = refl

  movedSlot : fromClient direct s1 ≡ fromClient other s0
  movedSlot = refl

  independent : fromClient direct s1 ≡ fromClient direct s0 → Void
  independent ()

  sameSlotsAnotherUnit :
    replay (load (Declaration.finish 4 7 shape) direct) (local s2) ≡ fromClient direct s2 → Void
  sameSlotsAnotherUnit ()

  unavailable : Table
  unavailable s0 = stopped s0
  unavailable r = direct r

  needsLast : decision (verify shape unavailable original) ≡ stopped s0
  needsLast = refl

  alias : Table
  alias s0 = done (left here)
  alias s1 = done (right here)
  alias s2 = stopped s2

  -- Two slots can refer to one introduction. No lookup of s2 is needed.
  aliases : decision (verify (pair (brand shared) (brand shared)) alias
              (pair (brand s0) (brand s1))) ≡ done refl
  aliases = refl

  wrongShape : decision (verify shape direct (brand s0)) ≡ invalid
  wrongShape = refl

  -- This fixture decodes before it compares.
  stoppedFirst : decision (verify shape unavailable (brand s0)) ≡ stopped s0
  stoppedFirst = refl

  -- A route must end exactly at a leaf.
  pairIsNotASite : decision (verify shape (λ _ → done (left here)) original) ≡ invalid
  pairIsNotASite = refl

  pastLeaf : decision (verify shape (λ _ → done (left (left (left here)))) original) ≡ invalid
  pastLeaf = refl
