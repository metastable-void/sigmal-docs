{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module FieldKeyContext where

open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import FunctionTerms using (Nat; suc; List; []; _∷_; _≡_; refl; sym; cong; cong₂; _∙_)
open import FunctionChecking using (Decide; yes; no)
open import FunctionNormalization using (absurd)
open import FunctionConversion using (Empty)
open import FunctionTyping using (env; _⊢_∶_)
open import LocalDefinitions using (In)
open import OptionWire using (Fin; first; next)
open import JointLevelComparison using (choose)
open import RecordKeyReplay using (Member; here; later; module Labels)
open import ClosedSymbols using (Key; text; bytes; natural; local; module Compare)
open import SiteParameters using (Injective; rename)
open import KeyPayloadTyping using (key)
import ResolvedKeyConversion as K

-- The input contains full origins, after checking each producer's own references.
record Table {S : Set} (ks : List (Key S)) : Set where
  constructor table
  field
    size : Nat
    origin : Fin size → S
    distinct : Injective origin
    used : ∀ i → Member (local (origin i)) ks
    index : ∀ {s} → Member (local s) ks → Σ (Fin size) (λ i → origin i ≡ s)
open Table

module Build {S : Set} (same : (x y : S) → Decide (x ≡ y)) where
  -- Scan the tail first. Only a previously unseen site adds a binder.
  reuse : ∀ {ks : List (Key S)} k (t : Table ks) →
          (∀ {s} → local s ≡ k → Σ (Fin (size t)) (λ i → origin t i ≡ s)) →
          Table (k ∷ ks)
  reuse k t old = table (size t) (origin t) (distinct t) (λ i → later (used t i))
    λ { here → old refl ; (later p) → index t p }

  fresh : ∀ {ks : List (Key S)} s (t : Table ks) →
          (Σ (Fin (size t)) (λ i → origin t i ≡ s) → Empty) → Table (local s ∷ ks)
  fresh {ks} s t absent = table (suc (size t)) extended unique occurs locate
    where
    extended : Fin (suc (size t)) → S
    extended first = s
    extended (next i) = origin t i

    unique : Injective extended
    unique {first} {first} _ = refl
    unique {first} {next i} eq = absurd (absent (i , sym eq))
    unique {next i} {first} eq = absurd (absent (i , eq))
    unique {next i} {next j} eq = cong next (distinct t eq)

    occurs : ∀ i → Member (local (extended i)) (local s ∷ ks)
    occurs first = here
    occurs (next i) = later (used t i)

    locate : ∀ {x} → Member (local x) (local s ∷ ks) →
             Σ (Fin (suc (size t))) (λ i → extended i ≡ x)
    locate here = first , refl
    locate (later p) with index t p
    ... | i , eq = next i , eq

  add : ∀ {ks : List (Key S)} k → Table ks → Table (k ∷ ks)
  add (text xs) t = reuse (text xs) t (λ ())
  add (bytes xs) t = reuse (bytes xs) t (λ ())
  add (natural n) t = reuse (natural n) t (λ ())
  add (local s) t with choose (size t) (λ i → origin t i ≡ s) (λ i → same (origin t i) s)
  ... | yes hit = reuse (local s) t (λ { refl → hit })
  ... | no miss = fresh s t miss

  build : ∀ (ks : List (Key S)) → Table ks
  build [] = table 0 (λ ()) (λ { {()} }) (λ ()) (λ ())
  build (k ∷ ks) = add k (build ks)

module Fields {S : Set} (same : (x y : S) → Decide (x ≡ y)) (ks : List (Key S)) where
  t = Build.build same ks
  n = size t
  module Keys = Compare same
  module Names = Labels Keys.equal
  module Check = K.Bindings n same (origin t)

  encode : ∀ {k} → Member k ks → Key (Fin n)
  encode {text xs} _ = text xs
  encode {natural x} _ = natural x
  encode {bytes xs} _ = bytes xs
  encode {local _} p = local (fst (index t p))

  back : ∀ {k} (p : Member k ks) → rename (origin t) (encode p) ≡ k
  back {text xs} _ = refl
  back {natural x} _ = refl
  back {bytes xs} _ = refl
  back {local _} p = cong local (snd (index t p))

  typed : ∀ {k} (p : Member k ks) → K.ctx n ⊢ K.Read.term n (encode p) ∶ K.up n key
  typed p = K.typed n (encode p)

  agrees : ∀ {k j} (p : Member k ks) (q : Member j ks) →
           Keys.answer (K.compare n (encode p) (encode q)) ≡ Keys.answer (Keys.equal k j)
  agrees p q = Check.sufficient (distinct t) (encode p) (encode q) ∙
    cong₂ (λ x y → Keys.answer (Keys.equal x y)) (back p) (back q)

  Converts : ∀ {k j} → Member k ks → Member j ks → Set
  Converts p q = In (env (K.ctx n)) (K.Read.term n (encode p)) (K.Read.term n (encode q))

  label : ∀ {k j} (p : Member k ks) (q : Member j ks) →
          Converts p q → Names.slot p ≡ Names.slot q
  label p q e with sym (back p) ∙
    (cong (rename (origin t)) (K.reflect n (encode p) (encode q) e) ∙ back q)
  ... | refl = Names.sameKey p q

  repeated : ∀ {k} (p q : Member k ks) → encode p ≡ encode q
  repeated {text xs} p q = refl
  repeated {natural x} p q = refl
  repeated {bytes xs} p q = refl
  repeated {local _} p q = cong local (distinct t (snd (index t p) ∙ sym (snd (index t q))))

  converts : ∀ {k j} (p : Member k ks) (q : Member j ks) →
             Names.slot p ≡ Names.slot q → Converts p q
  converts p q e with Names.sameSlot p q e
  ... | refl = K.preserve n (encode p) (encode q) (repeated p q)

module Cases where
  open import FunctionConversion using (U)
  open import RecordFieldComparison using (done; pending)
  open import RecordKeyReplay using (fieldAt; names; readFields; onLeft; onRight)
  open RecordKeyReplay.Cases using (twoTypes)
  open import SequenceLiterals using (module Lists)
  open Lists using (_++_)
  open import SiteBindings using (module Original; module Renamed; module Keys; sameOrigin;
                                 module Import; expected; original; missing)
  open K.Cases using () renaming (origin to source)
  import LocalSiteReplay as Local
  open Local.Owner Nat Nat Local.Anchor using (Origin)

  a b : Key Origin
  a = local (source first)
  b = local (source (next first))
  left = fieldAt a (U 0) ∷ fieldAt b (U 0) ∷ []
  right = fieldAt b (U 0) ∷ fieldAt a (U 0) ∷ []

  fromLeft : readFields Original.supply twoTypes ≡ done left
  fromLeft = refl

  fromRight : readFields Renamed.supply twoTypes ≡ done right
  fromRight = refl

  module Pair = Fields sameOrigin (names left ++ names right)

  twoSites : Pair.n ≡ 2
  twoSites = refl

  -- Slot 0 on the left and slot 1 on the right name the same site.
  alias : Pair.Converts (onLeft {xs = names left} (names right) here) (onRight (names left) (later here))
  alias = Pair.converts here (later (later (later here))) refl

  -- Slot 0 in each input names a different site.
  separate : Pair.Converts here (later (later here)) → Empty
  separate p with Pair.label here (later (later here)) p
  ... | ()

  copies = fieldAt a (U 0) ∷ fieldAt a (U 0) ∷ []

  repeated : readFields Keys.Copies.supply twoTypes ≡ done copies
  repeated = refl

  oneSite : Fields.n sameOrigin (names copies) ≡ 1
  oneSite = refl

  none : Fields.n sameOrigin (text [] ∷ natural 0 ∷ bytes [] ∷ []) ≡ 0
  none = refl

  unresolved : readFields (Import.supply expected original missing) twoTypes ≡ pending
  unresolved = refl
