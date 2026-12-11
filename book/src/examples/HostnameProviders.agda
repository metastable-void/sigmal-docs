{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module HostnameProviders where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)

data Name : Set where printer other : Name
data Issue : Set where missingFile denied invalid : Issue
data Result (A : Set) : Set where
  ok : A → Result A
  err : Issue → Result A

data Address : Set where printerAddress otherAddress : Address
data Server : Set where primary secondary : Server
Reply = Result (Maybe Address)
Settings = Result Server

data Plan : Set where
  done : Reply → Plan
  readConfig : (Settings → Plan) → Plan
  query : Server → Name → Plan
  system : Name → Plan

Lookup = Name → Plan
client : Lookup → Plan
client lookup = lookup printer

table : Lookup
table printer = done (ok (just printerAddress))
table other   = done (ok nothing)

configured : ((Settings → Plan) → Plan) → (Issue → Name → Plan) → Lookup
configured source onError name = source next
  where
  next : Settings → Plan
  next (ok s)  = query s name
  next (err e) = onError e name

report : Issue → Name → Plan
report e _ = done (err e)

fallback : Issue → Name → Plan
fallback denied name = system name
fallback missingFile name = report missingFile name
fallback invalid name = report invalid name

data Event : Set where
  readFile : Event
  sendQuery : Server → Name → Event
  systemLookup : Name → Event

data Observation : Set where
  observed : List Event → Reply → Observation

prepend : Event → Observation → Observation
prepend e (observed es r) = observed (e ∷ es) r

-- The caller supplies every response, including the system provider's answer.
module Run (dns : Server → Name → Reply) (host : Name → Reply) where
  run : Settings → Plan → Observation
  run cfg (done r)       = observed [] r
  run cfg (readConfig k) = prepend readFile (run cfg (k cfg))
  run cfg (query s n)    = observed (sendQuery s n ∷ []) (dns s n)
  run cfg (system n)     = observed (systemLookup n ∷ []) (host n)

  table-hit : ∀ cfg → run cfg (client table) ≡ observed [] (ok (just printerAddress))
  table-hit cfg = refl

  table-miss : ∀ cfg → run cfg (table other) ≡ observed [] (ok nothing)
  table-miss cfg = refl

  file-denied : ∀ n → run (err denied) (configured readConfig report n)
                     ≡ observed (readFile ∷ []) (err denied)
  file-denied n = refl

  selected-fallback : ∀ n → run (err denied) (configured readConfig fallback n)
                           ≡ observed (readFile ∷ systemLookup n ∷ []) (host n)
  selected-fallback n = refl

  invalid-with-fallback : ∀ n → run (err invalid) (configured readConfig fallback n)
                               ≡ observed (readFile ∷ []) (err invalid)
  invalid-with-fallback n = refl

  file-success : ∀ s n → run (ok s) (configured readConfig fallback n)
                        ≡ observed (readFile ∷ sendQuery s n ∷ []) (dns s n)
  file-success s n = refl

  memory-settings : ∀ cfg s n → run cfg (configured (λ k → k (ok s)) fallback n)
                               ≡ observed (sendQuery s n ∷ []) (dns s n)
  memory-settings cfg s n = refl
