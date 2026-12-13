{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module SiteBindings where

open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import FunctionTyping using (nil)
open import FunctionTerms using (Nat; suc; List; Term; _≡_; refl; _∙_; App; var)
open import FunctionConversion using (Both; both)
open import FunctionChecking using (Decide; yes; no)
open import FunctionNormalization using (natEq; absurd)
open import LocalSiteReplay using (Value; brand; pair; Anchor; first; module Owner)
open import ClosedSymbols using (Input; local; readEvidence; siteValue)
open import FamilyComparison using (module Declarations)
open import RecordFieldComparison using (Result; Attempt; done; pending; invalid; stopped; decision)
import RecordKeyReplay as Rows
import SymbolBootstrap as S
import IntegerProfile as P
import HeaderBindings as H
import FamilyConstructors as F

open Declarations (Input Nat) using (Declaration)
open Owner Nat Nat Anchor
open S.Routes Nat
open S.Inference Nat natEq

sameOrigin : (x y : Origin) → Decide (x ≡ y)
sameOrigin (at u d s a) (at v e t b) with natEq u v | natEq d e | sameTree s t | same a b
... | yes refl | yes refl | yes refl | yes refl = yes refl
... | no miss | _ | _ | _ = no λ { refl → miss refl }
... | _ | no miss | _ | _ = no λ { refl → miss refl }
... | _ | _ | no miss | _ = no λ { refl → miss refl }
... | _ | _ | _ | no miss = no λ { refl → miss refl }

-- Two pinned units each return the symbol of one local declaration.
owner : Nat → Value Origin
owner u = Declaration.finish u 7 (brand first)

standard : P.Carrier → Origin
standard P.natural = at 3 7 (brand first) first
standard P.signed = at 5 7 (brand first) first

-- The checker aligns every defining occurrence in one numbering with
-- its independently known origin. A private table alone cannot do this.
module Import (src : Value Origin) (v : Value Nat) (table : Table) where
  Good : Table → Set
  Good t = read (load src t) v ≡ done src
  verification = decision (CompareTrees.verify sameOrigin src table v)

  supply : Nat → Attempt Origin
  supply n with verification
  ... | invalid = invalid
  ... | stopped _ = pending
  ... | done _ with load src (infer v) n
  ...   | invalid = invalid
  ...   | stopped _ = pending
  ...   | done s = done s

  module Family = H.WithSites sameOrigin standard supply

  -- Every table that accounts for this whole value must agree at the slot.
  Evidence : Nat → Origin → Set
  Evidence n s = Both (Good table) (Both (Occurs v n)
    (∀ t → Good t → load src t n ≡ done s))

  supplied : ∀ n {s} → supply n ≡ done s → Evidence n s
  supplied n ok with verification | ok
  ... | invalid | ()
  ... | stopped _ | ()
  ... | done valid | q with find v n | q
  ...   | no _ | ()
  ...   | yes (p , used) | r with pick src p in key | r
  ...     | invalid | ()
  ...     | stopped _ | ()
  ...     | done _ | refl = both valid (both (p , used) λ t good →
    Reading.atPath (load src t) v p used good ∙ key)

  -- A claim about the origin may travel with the bytes or separately.
  -- In both cases the pinned inputs have to account for the reference.
  confirm : Nat → Origin → Attempt Origin
  confirm n claim with supply n
  ... | invalid = invalid
  ... | stopped e = stopped e
  ... | done s with sameOrigin claim s
  ...   | no _ = invalid
  ...   | yes _ = done claim

  confirmed : ∀ n claim {s} → confirm n claim ≡ done s → Both (claim ≡ s) (Evidence n s)
  confirmed n claim ok with supply n in known | ok
  ... | invalid | ()
  ... | stopped _ | ()
  ... | done s | p with sameOrigin claim s | p
  ...   | no _ | ()
  ...   | yes refl | refl = both refl (supplied n known)

  accepts : ∀ n claim → supply n ≡ done claim → confirm n claim ≡ done claim
  accepts n claim p rewrite p with sameOrigin claim claim
  ... | yes _ = refl
  ... | no neq = absurd (neq refl)

  witness : ∀ n d {b} → Family.resolve (local n) d ≡ F.ready b → Evidence n (standard P.natural)
  witness n d success with Family.confirmed (local n) d success
  ... | both _ ok with readEvidence supply (local n) ok
  ...   | siteValue p = supplied n p

  Accounted : List (Rows.Entry (Input Nat)) → Set
  Accounted xs = ∀ n → Rows.Member (local n) (Rows.names xs) →
                 Σ Origin λ s → Both (supply n ≡ done s) (Evidence n s)

  account : ∀ xs {fs} → Rows.readFields supply xs ≡ done fs → Accounted xs
  account xs ok n m with Rows.replayed supply xs ok m
  ... | key , eq with readEvidence supply (local n) eq
  ...   | siteValue {s = s} p = s , both p (supplied n p)

  one : Nat → Declaration → F.Result Term
  one n declaration = Family.inFamily (local n) declaration 0 (H.numeral 1)

module Comparison (src : Value Origin) (v : Value Nat) (t : Table)
                  (src′ : Value Origin) (v′ : Value Nat) (t′ : Table) where
  module L = Import src v t
  module R = Import src′ v′ t′

  checked : ∀ fuel Γ xs ys {b} →
            Rows.records sameOrigin fuel Γ L.supply R.supply xs ys ≡ done b →
            Both (L.Accounted xs) (R.Accounted ys)
  checked fuel Γ xs ys ok
    with Rows.readFields L.supply xs in l | Rows.readFields R.supply ys in r | ok
  ... | invalid | _ | ()
  ... | stopped _ | _ | ()
  ... | done _ | invalid | ()
  ... | done _ | stopped _ | ()
  ... | done _ | done _ | _ = both (L.account xs l) (R.account ys r)

sameNumber : ∀ i → natEq i i ≡ yes refl
sameNumber 0 = refl
sameNumber (suc i) rewrite sameNumber i = refl

-- In separate numberings either owner may use slot 0.
separate : ∀ u → Import.supply (owner u) (brand 0) (infer (brand 0)) 0 ≡
                 done (at u 7 (brand first) first)
separate u rewrite sameNumber u = refl

-- Within one numbering, no decoder can give a slot two distinct origins.
consistent : ∀ (decode : Nat → Result Nat Origin) n {a b} →
             read decode (pair (brand n) (brand n)) ≡ done (pair (brand a) (brand b)) → a ≡ b
consistent decode n eq with decode n | eq
... | invalid | ()
... | stopped _ | ()
... | done _ | refl = refl

expected = pair (owner 3) (owner 4)
original = pair (brand 0) (brand 1)
renamed = pair (brand 1) (brand 0)
collapsed = pair (brand 0) (brand 0)

module Original = Import expected original (infer original)
module Renamed = Import expected renamed (infer renamed)

viaOriginal : Original.one 0 H.numbers ≡ F.ready (App (App (var 3) (var 2)) (App (var 4) (var 2)))
viaOriginal = refl

origin : Original.supply 0 ≡ done (standard P.natural)
origin = refl

renumbered : Renamed.supply 1 ≡ Original.supply 0
renumbered = refl

viaRenamed : Renamed.one 1 H.numbers ≡ Original.one 0 H.numbers
viaRenamed = refl

wrongOwner : Renamed.one 0 H.numbers ≡ F.invalid
wrongOwner = refl

wrongKeys : Original.one 0 H.swapped ≡ F.invalid
wrongKeys = refl

stale : Import.one expected renamed (infer original) 1 H.numbers ≡ F.invalid
stale = refl

collision : Import.one expected collapsed (infer collapsed) 0 H.numbers ≡ F.invalid
collision = refl

alias : Import.one (pair (owner 3) (owner 3)) collapsed (infer collapsed) 0 H.numbers ≡
        Original.one 0 H.numbers
alias = refl

extra : Table
extra 2 = done (left here)
extra n = infer original n

unobserved : Import.one expected original extra 2 H.numbers ≡ F.unfinished
unobserved = refl

missing : Table
missing 1 = stopped 1
missing n = infer original n

incomplete : Import.one expected original missing 0 H.numbers ≡ F.unfinished
incomplete = refl

module Keys where
  open Rows.Cases using (row; maker; twoTypes)
  module Copies = Import (pair (owner 3) (owner 3)) original (infer original)
  compare = Rows.records {R = Nat} sameOrigin 0 nil Original.supply

  firstCopy : compare Copies.supply (row (local 0)) (row (local 0)) ≡ done true
  firstCopy = refl

  secondCopy : compare Copies.supply (row (local 0)) (row (local 1)) ≡ done true
  secondCopy = refl

  extraKey : compare Original.supply (row (local 0)) twoTypes ≡ done false
  extraKey = refl

  duplicate : compare Copies.supply (row (local 0)) twoTypes ≡ invalid
  duplicate = refl

  textOnly : compare (Import.supply expected original missing) (row maker) (row maker) ≡ done true
  textOnly = refl

-- The two pairs (0,1) and (1,2) have only slot 1 in common.
module Overlap where
  slots = pair original (pair (brand 1) (brand 2))
  client : Nat → F.Result Term
  client u = Import.one (pair expected (pair (owner u) (owner 5))) slots (infer slots) 0 H.numbers

  agrees : client 4 ≡ Original.one 0 H.numbers
  agrees = refl

  -- A conflict at 1 prevents relying even on 0 in this numbering.
  disagrees : client 3 ≡ F.invalid
  disagrees = refl

-- Compare the one-field record types after following both re-exports.
module Forwarded where
  open Rows.Cases using (row)
  open import FunctionConversion using (Empty)

  single = row (local 0)
  resolve : Nat → Nat → Attempt Origin
  resolve u = Import.supply (owner u) (brand 0) (infer (brand 0))

  compare : Nat → Nat → Attempt Bool
  compare u v = Rows.records sameOrigin 0 nil (resolve u) (resolve v) single single

  sameUnit : ∀ u → compare u u ≡ done true
  sameUnit u rewrite separate u | sameNumber u = refl

  copied : ∀ u v → (u ≡ v → Empty) → compare u v ≡ done false
  copied u v distinct rewrite separate u | separate v | sameNumber u with natEq v u
  ... | yes refl = absurd (distinct refl)
  ... | no _ = refl

  -- The observation can include the whole client, all import positions and
  -- every resolved byte string. For this fixed declaration only the unit varies.
  module Observation {A : Set} (observe : Nat → Nat → A) (decide : A → Attempt Bool)
                     (exact : ∀ u v → decide (observe u v) ≡ compare u v) where
    distinguishes : ∀ u v → observe u u ≡ observe u v → u ≡ v
    distinguishes u v e with natEq u v
    ... | yes p = p
    ... | no neq with exact u u | exact u v
    ...   | alias | copy rewrite sameUnit u | copied u v neq | e | alias with copy
    ...     | ()

  -- The same origin may have different private numbers in different payloads.
  natural = standard P.natural

  accepted : Both (Original.confirm 0 natural ≡ done natural) (Renamed.confirm 1 natural ≡ done natural)
  accepted = both refl refl

  wrongSlot : Renamed.confirm 0 natural ≡ invalid
  wrongSlot = refl

  copiedClaim : Import.confirm (owner 4) (brand 0) (infer (brand 0)) 0 natural ≡ invalid
  copiedClaim = refl

  changedOwner : Original.confirm 0 (at 3 8 (brand first) first) ≡ invalid
  changedOwner = refl

  splitAlias : Keys.Copies.confirm 1 (at 4 7 (brand first) first) ≡ invalid
  splitAlias = refl

  stillMissing : Import.confirm expected original missing 0 natural ≡ pending
  stillMissing = refl
