{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module PreludeSites where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Nat using (_+_; _==_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import RawTerms true
open import RawConversion true using (pick; Both; both)
open import RawTyping true using (Context; param)
open import RawEquality true using (yes; no)
open import RecordConversion using (select)
open import PreludeExports using (before; shift)
open import PreludeRationals using (Δ; prelude; move)
import PreludeLink as C
open import TargetEmbedding using (embed)
open import KeyPayloads using (instanceAt)
import FunctionTerms as F
import FunctionEmbedding as E
import KeyPayloadTyping as K

depth : Nat
depth = 52

prefix : before depth Δ ≡ just (E.context K.Γ)
prefix = refl

-- K.Γ ends in the site type. Its local symbol constructor is at 12.
key : Nat → Term
key i = App (embed (F.ren (λ j → depth + j) (instanceAt 12))) (var i)

read : Nat → Term → Maybe Term
read k (Rec _ ks _ vs) with select k ks
... | yes s = just (pick s vs)
... | no _ = nothing
read k _ = nothing

-- A wrapper takes its payload type after the brand.
carrier : Maybe Term → Maybe Term
carrier (just (App (App (var 3) b) _)) = just (App (var 3) b)
carrier t = t

elements : Maybe Term → Maybe Term
elements (just (App _ (RCons _ _ t (RNil _)))) = just t
elements _ = nothing

-- Drop the final parameter of List or Fin, keeping its brand.
list : Maybe Term → Maybe Term
list (just (App f _)) = just f
list _ = nothing

fin : Maybe Term → Maybe Term
fin (just (App _ (App f _))) = just f
fin _ = nothing

-- More is at 17. Its first field lies under the brand binder.
more : Maybe Context → Maybe Term
more (just (param _ (Pi _ (Pi (App f _) _)))) = just (ren (liftR inner (λ i → 18 + i)) f)
more _ = nothing

-- Only a parameter of the abstract site type counts. Local definitions fail.
parameter : Nat → Maybe Context → Maybe Nat
parameter i (just (param _ (var k))) = just (suc i + k)
parameter i _ = nothing

site : Nat → Maybe Nat
site i = parameter i (before i Δ)

-- The unit value has a constructor head and shares the site of its type.
data Role : Set where
  natural signed rational boolean singleton unit text bytes terminated sequence bounded copy : Role

record Entry : Set where
  constructor entry
  field
    value : Maybe Term
    head index : Nat
open Entry public

row : Role → Entry
row natural = entry (carrier (read 0 prelude)) 41 50
row signed = entry (carrier (read 1 prelude)) 37 51
row rational = entry (carrier (read 2 prelude)) 30 33
row boolean = entry (carrier (read 3 prelude)) 46 48
row singleton = entry (carrier (read 4 prelude)) 43 49
row unit = entry (carrier (read 5 prelude)) 42 49
row text = entry (carrier (read 7 prelude)) 3 5
row bytes = entry (carrier (read 8 prelude)) 3 4
row terminated = entry (carrier (read 9 prelude)) 19 21
row sequence = entry (list (elements (read 7 prelude))) 10 11
row bounded = entry (fin (elements (read 8 prelude))) 25 27
-- Transport the test copy through the same substitutions as CString.
row copy = entry (just (sub (move 33) (sub (shift 17) (embed C.copyType)))) 19 20

branded : Entry → Term
branded e = App (var (head e)) (key (index e))

Uses : Entry → Set
Uses e = Both (value e ≡ just (branded e))
              (site (index e) ≡ just depth)

installed : ∀ e → Uses (row e)
installed natural = both refl refl
installed signed = both refl refl
installed rational = both refl refl
installed boolean = both refl refl
installed singleton = both refl refl
installed unit = both refl refl
installed text = both refl refl
installed bytes = both refl refl
installed terminated = both refl refl
installed sequence = both refl refl
installed bounded = both refl refl
installed copy = both refl refl

sameList : list (elements (read 8 prelude)) ≡ just (branded (row sequence))
sameList = refl

sameFin : more (before 17 Δ) ≡ just (ren suc (branded (row bounded)))
sameFin = refl

-- Scan the direct site parameters between this prelude and the key prefix.
include : Nat → Maybe Nat → List Nat → List Nat
include i (just n) xs with n == depth
... | true = i ∷ xs
... | _ = xs
include i nothing xs = xs

collect : Nat → Nat → List Nat
collect zero i = []
collect (suc k) i = include i (site i) (collect k (suc i))

binder : Role → Nat
binder e = index (row e)

allSites : collect depth 0 ≡ binder bytes ∷ binder text ∷ binder sequence ∷ binder copy ∷ binder terminated ∷
  binder bounded ∷ binder rational ∷ binder boolean ∷ binder singleton ∷ binder natural ∷ binder signed ∷ []
allSites = refl
