{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module SymbolBootstrap where

open import FunctionChecking using (Decide)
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
module Routes (Slot : Set) where
  open import LocalSiteReplay using (Value; brand; pair; Anchor; first; second; shared;
                                      module Owner; Void)
  open import RecordFieldComparison using (invalid; stopped; andThen)
  open import FunctionChecking using (yes; no; Judgment; incomplete)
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

  -- Compare binders within one owner or completed origins across owners.
  module CompareTrees {K : Set} (equal : (x y : K) → Decide (x ≡ y)) where
    sameTree : (s t : Value K) → Decide (s ≡ t)
    sameTree (brand a) (brand b) with equal a b
    ... | yes refl = yes refl
    ... | no diff = no λ { refl → diff refl }
    sameTree (pair a b) (pair x y) with sameTree a x | sameTree b y
    ... | yes refl | yes refl = yes refl
    ... | no diff | _ = no λ { refl → diff refl }
    ... | yes _ | no diff = no λ { refl → diff refl }
    sameTree (brand _) (pair _ _) = no λ ()
    sameTree (pair _ _) (brand _) = no λ ()

    verify : (src : Value K) (table : Table) (v : Value Slot) →
             Judgment Slot (read (load src table) v ≡ done src)
    verify src table v with read (load src table) v
    ... | invalid = no λ ()
    ... | stopped r = incomplete r
    ... | done a with sameTree a src
    ...   | yes p = yes (cong done p)
    ...   | no diff = no λ q → diff (doneValue q)

  open CompareTrees same public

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

module Inference (Slot : Set) (sameSlot : (x y : Slot) → Decide (x ≡ y)) where
  open import Agda.Builtin.Sigma using (Σ; _,_)
  open import LocalSiteReplay using (Value; brand; pair; Anchor; module Owner)
  open import FunctionConversion using (Empty)
  open import FunctionChecking using (yes; no)
  open import RecordFieldComparison using (invalid; stopped; andThen)
  open import ClosedSymbols using (doneValue)
  open Routes Slot

  Occurs : Value Slot → Slot → Set
  Occurs v n = Σ Route λ p → pick v p ≡ done n

  find : ∀ v n → Decide (Occurs v n)
  find (brand k) n with sameSlot k n
  ... | yes refl = yes (here , refl)
  ... | no diff = no λ { (here , eq) → diff (doneValue eq) ; (left _ , ()) ; (right _ , ()) }
  find (pair a b) n with find a n
  ... | yes (p , ok) = yes (left p , ok)
  ... | no miss with find b n
  ...   | yes (p , ok) = yes (right p , ok)
  ...   | no skip = no λ { (here , ()) ; (left p , ok) → miss (p , ok) ; (right p , ok) → skip (p , ok) }

  infer : Value Slot → Table
  infer v n with find v n
  ... | yes (p , _) = done p
  ... | no _ = stopped n

  -- Any successful reading fixes the meaning of every occurrence.
  module Reading {K : Set} (resolve : Slot → Result Slot K) where
    -- Projecting after a complete read also agrees on paths that miss a leaf.
    project : ∀ v p {src} → read resolve v ≡ done src →
              andThen (pick v p) resolve ≡ pick src p
    project (brand n) p with resolve n in eq
    ... | invalid = λ ()
    ... | stopped _ = λ ()
    ... | done _ with p
    ...   | here = λ { refl → eq }
    ...   | left q = λ { refl → refl }
    ...   | right q = λ { refl → refl }
    project (pair a b) p with read resolve a in l | read resolve b in r
    ... | invalid | _ = λ ()
    ... | stopped _ | _ = λ ()
    ... | done _ | invalid = λ ()
    ... | done _ | stopped _ = λ ()
    ... | done _ | done _ with p
    ...   | here = λ { refl → refl }
    ...   | left q = λ { refl → project a q l }
    ...   | right q = λ { refl → project b q r }

    atPath : ∀ v p {n src} → pick v p ≡ done n → read resolve v ≡ done src →
             resolve n ≡ pick src p
    atPath v p hit ok = cong (λ a → andThen a resolve) (sym hit) ∙ project v p ok

    forced : ∀ v {src} → read resolve v ≡ done src →
             ∀ n → Occurs v n → resolve n ≡ load src (infer v) n
    forced v ok n used with find v n
    ... | yes (p , eq) = atPath v p eq ok
    ... | no miss with miss used
    ...   | ()

    least : ∀ v {src} → read resolve v ≡ done src →
            ∀ n → Extends (load src (infer v) n) (resolve n)
    least v ok n with find v n
    ... | yes (p , eq) rewrite atPath v p eq ok = fixed
    ... | no _ = retry

    agree : ∀ v {g} → (∀ n → Occurs v n → resolve n ≡ g n) → read resolve v ≡ read g v
    agree (brand n) same rewrite same n (here , refl) = refl
    agree (pair a b) {g} same
      rewrite agree a {g} (λ { n (p , ok) → same n (left p , ok) })
            | agree b {g} (λ { n (p , ok) → same n (right p , ok) }) = refl

    recover : ∀ v {src} → read resolve v ≡ done src → read (load src (infer v)) v ≡ done src
    recover v {src} ok = sym (agree v {load src (infer v)} (forced v ok)) ∙ ok

  -- Two already checked parts share a numbering. Check agreement only where both use a slot.
  module Together {K : Set} (f g : Slot → Result Slot K) (a b : Value Slot) {x y : Value K}
                  (firstOK : read f a ≡ done x) (secondOK : read g b ≡ done y) where
    Shared = ∀ n → Occurs a n → Occurs b n → f n ≡ g n
    whole = load (pair x y) (infer (pair a b))

    necessary : ∀ h → read h (pair a b) ≡ done (pair x y) → Shared
    necessary h ok n (p , s) (q , t) =
      (Reading.atPath f a p s firstOK ∙ sym (Reading.atPath h (pair a b) (left p) s ok)) ∙
      (Reading.atPath h (pair a b) (right q) t ok ∙ sym (Reading.atPath g b q t secondOK))

    firstPart : ∀ n → Occurs a n → f n ≡ whole n
    firstPart n used with find a n
    ... | yes (p , s) = Reading.atPath f a p s firstOK
    ... | no miss with miss used
    ...   | ()

    secondPart : Shared → ∀ n → Occurs b n → g n ≡ whole n
    secondPart same n used with find a n
    ... | yes (p , s) = sym (same n (p , s) used) ∙ Reading.atPath f a p s firstOK
    ... | no _ with find b n
    ...   | yes (q , t) = Reading.atPath g b q t secondOK
    ...   | no miss with miss used
    ...     | ()

    sufficient : Shared → read whole (pair a b) ≡ done (pair x y)
    sufficient same rewrite sym (Reading.agree f a {whole} firstPart) ∙ firstOK
                          | sym (Reading.agree g b {whole} (secondPart same)) ∙ secondOK = refl

  -- Agreement includes the whole origin, even if the paths differ.
  open Owner Nat Nat Anchor

  unique : ∀ u d src v t t′ n → Occurs v n →
           read (load src t) v ≡ done src → read (load src t′) v ≡ done src →
           let owner = Declaration.finish u d src in load owner t n ≡ load owner t′ n
  unique u d src v t t′ n atSite ok ok′ =
    Reading.forced (load owner t) v (completeKeys u d src t v ok) n atSite ∙
    sym (Reading.forced (load owner t′) v (completeKeys u d src t′ v ok′) n atSite)
    where owner = Declaration.finish u d src

  -- While checking the tree itself every queried slot occurs.
  Final : ∀ {A} → Result Slot A → Set
  Final answer = ∀ n → answer ≡ stopped n → Empty

  next : ∀ {A B} (r : Result Slot A) (f : A → Result Slot B) →
         Final r → (∀ a → Final (f a)) → Final (andThen r f)
  next (done x) f _ all = all x
  next invalid f _ all = λ _ ()
  next (stopped n) f bad all with bad n refl
  ... | ()

  closed : ∀ {K} (v : Value K) p → Final (pick v p)
  closed (pair a b) (left p) = closed a p
  closed (pair a b) (right p) = closed b p
  closed (pair a b) here _ ()
  closed (brand a) here _ ()
  closed (brand a) (left p) _ ()
  closed (brand a) (right p) _ ()

  used : ∀ {K} (src : Value K) v n → Occurs v n → Final (load src (infer v) n)
  used src v n ok with find v n
  ... | yes (p , _) = closed src p
  ... | no absent with absent ok
  ...   | ()

  finished : ∀ {K} (f : Slot → Result Slot K) v →
             (∀ n → Occurs v n → Final (f n)) → Final (read f v)
  finished f (brand n) all = next (f n) (λ k → done (brand k)) (all n (here , refl)) λ _ _ ()
  finished f (pair a b) all =
    next (read f a) (λ l → andThen (read f b) λ r → done (pair l r))
      (finished f a λ { n (p , eq) → all n (left p , eq) }) λ l →
    next (read f b) (λ r → done (pair l r))
      (finished f b λ { n (p , eq) → all n (right p , eq) }) λ _ _ ()

  noMissingSlot : ∀ {K} (src : Value K) v → Final (read (load src (infer v)) v)
  noMissingSlot src v = finished (load src (infer v)) v (used src v)

  -- A client may use only the slots the comparison actually determined.
  clientKey : ∀ u d src v → read (load src (infer v)) v ≡ done src →
              Slot → Result Slot (Key Origin)
  clientKey u d src v _ n = replay (load (Declaration.finish u d src) (infer v)) (local n)

  absentKey : ∀ u d src v ok n → (Occurs v n → Empty) →
              clientKey u d src v ok n ≡ stopped n
  absentKey u d src v ok n absent with find v n
  ... | no _ = refl
  ... | yes found with absent found
  ...   | ()

module Occurrences where
  open import LocalSiteReplay using (Value; brand; pair; Anchor; first; second; shared;
                                      exchange; exports; eval; empty; Void)
  open import RecordFieldComparison using (invalid; stopped; decision)
  open import FunctionNormalization using (natEq)
  open Routes Nat public
  open Inference Nat natEq
  open Paths using (shape; origin)

  number : Anchor → Nat
  number shared = 2
  number first = 1
  number second = 0

  original renamed : Value Nat
  original = eval number empty exports
  renamed = eval (λ k → number (exchange k)) empty exports

  direct other : Table
  direct 2 = done (left (left here))
  direct 1 = done (right (left here))
  direct 0 = done (right (right here))
  direct n = stopped n
  other 2 = done (left (right here))
  other 1 = direct 0
  other 0 = direct 1
  other n = stopped n

  checked : decision (verify shape direct original) ≡ done refl
  checked = refl

  checkedAgain : decision (verify shape other renamed) ≡ done refl
  checkedAgain = refl

  decoderAlone : decision (verify shape other original) ≡ invalid
  decoderAlone = refl

  collapsed : decision (verify shape direct
    (pair (pair (brand 2) (brand 2)) (pair (brand 1) (brand 1)))) ≡ invalid
  collapsed = refl

  inferred : decision (verify shape (infer original) original) ≡ done refl
  inferred = refl

  inferredAgain : decision (verify shape (infer renamed) renamed) ≡ done refl
  inferredAgain = refl

  stale : decision (verify shape (infer original) renamed) ≡ invalid
  stale = refl

  -- Different numberings can refer to the same completed key.
  sharedKey : clientKey 3 7 shape original refl 2 ≡ done (local (origin 3 shared))
  sharedKey = refl

  sameKey : clientKey 3 7 shape original refl 2 ≡ clientKey 3 7 shape renamed refl 2
  sameKey = refl

  movedSlot : clientKey 3 7 shape original refl 1 ≡ clientKey 3 7 shape renamed refl 0
  movedSlot = refl

  independent : clientKey 3 7 shape original refl 1 ≡ clientKey 3 7 shape original refl 0 → Void
  independent ()

  sameSlotsAnotherUnit : clientKey 4 7 shape original refl 2 ≡ clientKey 3 7 shape original refl 2 → Void
  sameSlotsAnotherUnit ()

  unavailable : Table
  unavailable 0 = stopped 0
  unavailable r = direct r

  needsLast : decision (verify shape unavailable original) ≡ stopped 0
  needsLast = refl

  -- Two slots reach one introduction. Slot 0 never occurs.
  repeated = pair (brand shared) (brand shared)
  twoSlots = pair (brand 2) (brand 3)

  alias : Table
  alias 2 = done (left here)
  alias 3 = done (right here)
  alias n = stopped n

  aliases : decision (verify repeated alias twoSlots) ≡ done refl
  aliases = refl

  extra : Table
  extra 0 = done (left here)
  extra n = alias n

  unusedEntry : decision (verify repeated extra twoSlots) ≡ done refl
  unusedEntry = refl

  noExtraKey : clientKey 3 7 repeated twoSlots
    (Reading.recover (load repeated extra) twoSlots refl) 0 ≡ stopped 0
  noExtraKey = refl

  aliasKeys : clientKey 3 7 repeated twoSlots refl 2 ≡ clientKey 3 7 repeated twoSlots refl 3
  aliasKeys = refl

  -- Two individually valid readings can contradict one another.
  alone : ∀ (a : Anchor) → read (load (brand a) (infer (brand 0))) (brand 0) ≡ done (brand a)
  alone a = refl

  conflict : let v = pair (brand 0) (brand 0)
             in decision (verify (pair (brand first) (brand second)) (infer v) v) ≡ invalid
  conflict = refl

  wrongShape : decision (verify shape direct (brand 0)) ≡ invalid
  wrongShape = refl

  -- This fixture decodes before it compares.
  stoppedFirst : decision (verify shape unavailable (brand 0)) ≡ stopped 0
  stoppedFirst = refl

  -- A route must end exactly at a leaf.
  pairIsNotASite : decision (verify shape (λ _ → done (left here)) original) ≡ invalid
  pairIsNotASite = refl

  pastLeaf : decision (verify shape (λ _ → done (left (left (left here)))) original) ≡ invalid
  pastLeaf = refl
