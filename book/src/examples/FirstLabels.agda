{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module FirstLabels where

open import Agda.Builtin.Bool using (Bool; true; false)
open import FunctionTerms using (Nat; zero; suc; List; []; _∷_; Term; var; App; Pi; ren; _≡_; refl; cong; _∙_)
open import FunctionConversion using (U; Empty)
open import FunctionTyping using (Context; nil; param; _⊢_∶_; variable′; apply′; hereP; skipP)
open import FunctionNormalization using (module WithBudget; outcome; accepted)
open import FunctionBinders using (bind; result)
open import ClosedSymbols using (Input; Key; text; natural; bytes; local; replay; module Compare)
open import FunctionChecking using (Decide; yes; no)
open import ConstructorScope using (smaller; remove; round-trip)
open import RecordFieldComparison using (Attempt; andThen; done; invalid; pending)
open import FamilyComparison using (module Declarations)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import SequenceLiterals using (Scalar; scalar; yes; module Text; module Bytes)
open import SymbolBootstrap using (module Public)
import FamilyConstructors as F

-- Nearest first: C, E, Sequence, S, Z, Count.
Γ = param (param (param (param (param (param nil (U 0)) (var 0))
    (Pi (var 1) (var 2))) (U 0)) (var 0)) (Pi (var 4) (Pi (var 2) (var 3)))

-- The prefix must check with any site table, including an empty one.
module Prefix {Ref Site : Set} (load : Ref → Attempt Site) (same : (x y : Site) → Decide (x ≡ y)) where
  module K = Compare same
  open Declarations (Key Site)
  open Using (λ a b → K.answer (K.equal a b))

  zeroCase = result (var 0)
  stepCase = bind (var 0) (result (var 1))

  count : Key Site → Key Site → Declaration
  count z s = coreDecl (result (U 0)) 0 (keyed z zeroCase ∷ keyed s stepCase ∷ [])

  label : Input Ref → Attempt (Key Site)
  label = replay load

  embed : Input Empty → Input Ref
  embed (text xs) = text xs
  embed (natural n) = natural n
  embed (bytes xs) = bytes xs
  embed (local ())

  independent : ∀ a → label (embed a) ≡ replay (λ ()) a
  independent (text xs) = refl
  independent (natural n) = refl
  independent (bytes xs) = refl

  Z S : Input Ref
  Z = text (90 ∷ [])
  S = text (83 ∷ [])

  check : Input Ref → Input Ref → Attempt (F.Result Bool)
  check a b = andThen (label Z) λ z → andThen (label S) λ s →
    andThen (label a) λ x → andThen (label b) λ y →
    done (compareExports 0 nil (count z s) one (var 2) (count x y) one (var 2))
    where one = App (var 0) (var 1)

  reverseOrder : Attempt (F.Result Bool)
  reverseOrder = andThen (label Z) λ z → andThen (label S) λ s →
    done (compareExports 0 nil (count z s) (App (var 0) (var 1)) (var 2)
      (coreDecl (result (U 0)) 0 (keyed s stepCase ∷ keyed z zeroCase ∷ []))
      (App (var 1) (var 0)) (var 2))

  reordered : reverseOrder ≡ done (F.ready true)
  reordered = refl

  validCount : check Z S ≡ done (F.ready true)
  validCount = refl

  wrongRole : check S Z ≡ done (F.ready false)
  wrongRole = refl

  wrongTag : check Z (bytes (83 ∷ [])) ≡ done (F.ready false)
  wrongTag = refl

  missingSite : ∀ r → load r ≡ pending → check Z (local r) ≡ pending
  missingSite r eq rewrite eq = refl

  distinctSite : ∀ r s → load r ≡ done s → check Z (local r) ≡ done (F.ready false)
  distinctSite r s eq rewrite eq = refl

  duplicate : check Z Z ≡ done F.invalid
  duplicate = refl

  badScalar : check Z (text (0xD800 ∷ [])) ≡ invalid
  badScalar = refl

  -- In C's first field, index 3 skips the new family, S and Z to reach Count.
  bootstrap : Attempt (F.Result Context)
  bootstrap = andThen (label Z) λ z → andThen (label S) λ s →
    andThen (label (text (69 ∷ []))) λ e → andThen (label (text (67 ∷ []))) λ c →
    done (contextAfter 0 nil (count z s ∷
      coreDecl (result (U 0)) 0 (keyed e zeroCase ∷
        keyed c (bind (var 3) (bind (var 1) (result (var 2)))) ∷ []) ∷ []))

  start : bootstrap ≡ done (F.ready Γ)
  start = refl

module Initial = Prefix {Empty} {Empty} (λ ()) (λ ())

unary : Nat → Term
unary zero = var 4
unary (suc n) = App (var 3) (unary n)

cells : List Nat → Term
cells [] = var 1
cells (n ∷ ns) = App (App (var 0) (unary n)) (cells ns)

-- Recheck the final context and the sequence for the name S.
example : outcome (WithBudget.replay 0 Γ (var 2) (cells (83 ∷ []))) ≡ accepted
example = refl

counts : ∀ n → Γ ⊢ unary n ∶ var 5
counts zero = variable′ (skipP (skipP (skipP (skipP hereP))))
counts (suc n) = apply′ (variable′ (skipP (skipP (skipP hereP)))) (counts n)

sequences : ∀ ns → Γ ⊢ cells ns ∶ var 2
sequences [] = variable′ (skipP hereP)
sequences (n ∷ ns) = apply′ (apply′ (variable′ hereP) (counts n)) (sequences ns)

-- Each successful reading identifies the entire constructor term.
Reading : ∀ {A : Set} → (A → Term) → Term → Set
Reading write t = Maybe (Σ _ λ a → t ≡ write a)

readCount : ∀ t → Reading unary t
readCount (var 4) = just (0 , refl)
readCount (App (var 3) t) with readCount t
... | just (n , refl) = just (suc n , refl)
... | nothing = nothing
readCount _ = nothing

recoverCount : ∀ n → readCount (unary n) ≡ just (n , refl)
recoverCount zero = refl
recoverCount (suc n) rewrite recoverCount n = refl

readCells : ∀ t → Reading cells t
readCells (var 1) = just ([] , refl)
readCells (App (App (var 0) h) t) with readCount h | readCells t
... | just (n , refl) | just (ns , refl) = just (n ∷ ns , refl)
... | _ | _ = nothing
readCells _ = nothing

recoverCells : ∀ ns → readCells (cells ns) ≡ just (ns , refl)
recoverCells [] = refl
recoverCells (n ∷ ns) rewrite recoverCount n | recoverCells ns = refl

-- Read terms only after removing the bindings added since Γ.
shift : Nat → Term → Term
shift zero t = t
shift (suc k) t = ren suc (shift k t)

inPrefix : Nat → Term → Maybe Term
inPrefix zero t = just t
inPrefix (suc k) t with smaller 0 t
... | nothing = nothing
... | just u = inPrefix k u

restored : ∀ k t → inPrefix k (shift k t) ≡ just t
restored zero t = refl
restored (suc k) t rewrite round-trip 0 (shift k t) = restored k t

original : ∀ k t {u} → inPrefix k t ≡ just u → shift k u ≡ t
original zero t refl = refl
original (suc k) t eq with remove 0 t | eq
... | no _ | ()
... | yes (v , p) | q = cong (ren suc) (original k v q) ∙ p

validate : ∀ {A : Set} → (List Nat → Maybe A) → Nat → Term → Maybe A
validate v k t with inPrefix k t
... | nothing = nothing
... | just u with readCells u
...   | nothing = nothing
...   | just (ns , _) = v ns

validateCells : ∀ {A : Set} (v : List Nat → Maybe A) k ns →
                validate v k (shift k (cells ns)) ≡ v ns
validateCells v k ns rewrite restored k (cells ns) | recoverCells ns = refl

validateExact : ∀ {A : Set} (v : List Nat → Maybe A) (write : A → List Nat) →
                (∀ ns {a} → v ns ≡ just a → write a ≡ ns) →
                ∀ k t {a} → validate v k t ≡ just a → shift k (cells (write a)) ≡ t
validateExact v write exact k t ok with inPrefix k t in p | ok
... | nothing | ()
... | just u | q with readCells u | q
...   | nothing | ()
...   | just (ns , refl) | r rewrite exact ns r = original k t p

textExact = validateExact Text.replay Text.encode Text.exact
bytesExact = validateExact Bytes.replay Bytes.encode Bytes.exact

-- Under a new binding, slot 1 now names C. Only slot 2 names E.
oldSlot : validate Text.replay 1 (var 1) ≡ nothing
oldSlot = refl

emptyText : validate Text.replay 1 (var 2) ≡ just []
emptyText = refl

mentionsLocal : validate Text.replay 1 (App (App (var 1) (var 0)) (var 2)) ≡ nothing
mentionsLocal = refl

scalarOnly : validate Text.replay 0 (cells (256 ∷ [])) ≡ just (scalar 256 yes ∷ [])
scalarOnly = refl

tooWide : validate Bytes.replay 0 (cells (256 ∷ [])) ≡ nothing
tooWide = refl

module Agreement (Site : Set) (n t b : Site) where
  module P = Public Site n t b

  asKey : Maybe (List Scalar) → Attempt (Key Site)
  asKey nothing = invalid
  asKey (just xs) = done (P.key (P.fromText (P.wrap xs)))

  agrees : ∀ k ns → asKey (validate Text.replay k (shift k (cells ns))) ≡
    replay {R = Empty} (λ ()) (text ns)
  agrees k ns rewrite validateCells Text.replay k ns with Text.replay ns
  ... | nothing = refl
  ... | just _ = refl
