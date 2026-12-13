{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ResolvedKeyConversion where

open import FunctionTerms
open import FunctionTyping using (Context; Valid; param; param✓; env; _⊢_∶_; variable′; hereP; apply′; renameTyped; weakenP)
open import FunctionConversion using (U; Empty; _≈_; equal; variableHead; applied; Neutral; opaqueHead)
open import LocalDefinitions using (In; raw; expanded; dropRaised; expand; substIn; supply; expandShift)
open import NeutralConversion using (decompose; argument; bound; lastArgument; module FreshFamily)
open import OptionWire using (Fin; first; next)
open import IntegerConversions using (magnitude)
open import ResidueWidths using (same-index)
open import ClosedSymbols using (Key; text; natural; bytes; local; module Compare)
open import JointLevelComparison using (left; right; mapDecision)
open import FunctionChecking using (Decide; Judgment; yes; no; incomplete; module ReplayEvidence)
open import FunctionNormalization using (natEq; outcome; accepted; module WithBudget)
import SiteParameters as Sites
open import KeyPayloads using (instanceAt)
open import KeyPayloadTyping using (Γ; key; slot; sequence; points; formed; module Literals)
open Literals using (textTrees; byteTrees)
import FiniteSums as D
import KeyPayloadConversion as K

count : Nat → Term
count zero = var 21
count (suc n) = App (var 20) (count n)

number : ∀ n → Γ ⊢ count n ∶ var 22
number zero = slot 21 refl
number (suc n) = apply′ (slot 20 refl) (number n)

-- Each new binder has the site type X. In Γ it is the most recent variable.
ctx : Nat → Context
ctx zero = Γ
ctx (suc n) = param (ctx n) (var n)

-- Validate the original declarations once. Each extension uses the same X.
base : ∀ {E Δ T t} (j : Judgment E (ReplayEvidence.Interface Δ T t)) → outcome j ≡ accepted → Valid Δ
base (yes p) _ = ReplayEvidence.Interface.contextOK p
base (no _) ()
base (incomplete _) ()

carrier : ∀ n → ctx n ⊢ var n ∶ U 0
carrier zero = slot 0 refl
carrier (suc n) = renameTyped weakenP (carrier n)

valid : ∀ n → Valid (ctx n)
valid zero = base (WithBudget.replay 0 Γ (U 0) (var 0)) refl
valid (suc n) = param✓ (valid n) (carrier n)

up : Nat → Term → Term
up zero t = t
up (suc n) t = ren suc (up n t)

lift : ∀ n {t A} → Γ ⊢ t ∶ A → ctx n ⊢ up n t ∶ up n A
lift zero p = p
lift (suc n) p = renameTyped weakenP (lift n p)

distribute : ∀ n f x → up n (App f x) ≡ App (up n f) (up n x)
distribute zero _ _ = refl
distribute (suc n) f x = cong (ren suc) (distribute n f x)

module Read (n : Nat) where
  tag : Key (Fin n) → Nat
  tag (text _) = 15
  tag (natural _) = 14
  tag (bytes _) = 13
  tag (local _) = 12

  payload : Key (Fin n) → Term
  payload (text xs) = up n (sequence points (textTrees xs))
  payload (natural k) = up n (count k)
  payload (bytes xs) = up n (sequence D.octet (byteTrees xs))
  payload (local i) = var (magnitude i)

  term : Key (Fin n) → Term
  term k = App (up n (instanceAt (tag k))) (payload k)

  old : ∀ {f x} → Γ ⊢ App f x ∶ key → ctx n ⊢ App (up n f) (up n x) ∶ up n key
  old {f} {x} p with lift n p
  ... | q rewrite distribute n f x = q

siteHead : ∀ n → ctx n ⊢ up n (instanceAt 12) ∶ Pi (var n) (ren suc (up n key))
siteHead zero = apply′ (apply′ (apply′ (slot 12 refl) (apply′ (slot 3 refl) (formed points)))
                         (apply′ (slot 3 refl) (formed D.octet))) (slot 0 refl)
siteHead (suc n) with renameTyped (weakenP {A = var n}) (siteHead n)
... | p rewrite renWeaken suc (up n key) = p

siteTyped : ∀ n (i : Fin n) → ctx n ⊢ Read.term n (local i) ∶ up n key
siteTyped (suc n) first with apply′ (siteHead (suc n)) (variable′ hereP)
... | p rewrite dropRaised (var 0) (up (suc n) key) = p
siteTyped (suc n) (next i) = renameTyped weakenP (siteTyped n i)

numberHead : Γ ⊢ instanceAt 14 ∶ Pi (var 22) (ren suc key)
numberHead = apply′ (apply′ (apply′ (slot 14 refl) (apply′ (slot 3 refl) (formed points)))
                      (apply′ (slot 3 refl) (formed D.octet))) (slot 0 refl)

typed : ∀ n k → ctx n ⊢ Read.term n k ∶ up n key
typed n (text xs) = Read.old n (K.typed (left xs))
typed n (bytes xs) = Read.old n (K.typed (right xs))
typed n (natural k) = Read.old n (apply′ numberHead (number k))
typed n (local i) = siteTyped n i

-- Lowering is a fact about raw conversion. No inhabitant of the site type is needed.
strip : ∀ n {x y} → In (env (ctx n)) (up n x) (up n y) → In (env Γ) x y
strip zero e = e
strip (suc n) {x} {y} e = strip n {x} {y} (FreshFamily.lower {a = up n x} {up n y} e)

oldEq : ∀ n {f x y} → In (env (ctx n)) (App (up n f) (up n x)) (App (up n f) (up n y)) →
        In (env Γ) (App f x) (App f y)
oldEq n {f} {x} {y} e rewrite sym (distribute n f x) | sym (distribute n f y) =
  strip n {App f x} {App f y} e

sameCount : ∀ a b → In (env Γ) (count a) (count b) → a ≡ b
sameCount zero zero e = refl
sameCount zero (suc b) e with decompose (variableHead 21) (K.one 20) (expanded e)
... | ()
sameCount (suc a) zero e with decompose (K.one 20) (variableHead 21) (expanded e)
... | ()
sameCount (suc a) (suc b) e = cong suc (sameCount a b (lastArgument (variableHead 20) (variableHead 20) e))

raised : ∀ {t} → Neutral t → Neutral (ren suc t)
raised (variableHead i) = variableHead (suc i)
raised (opaqueHead i) = opaqueHead i
raised (applied h) = applied (raised h)

siteRigid : ∀ n → Neutral (sub (expand (env (ctx n))) (up n (instanceAt 12)))
siteRigid zero = K.three 12
siteRigid (suc n) rewrite expandShift (expand (env (ctx n))) (expand (env (ctx (suc n))))
                                      (λ _ → refl) (up n (instanceAt 12)) = raised (siteRigid n)

stays : ∀ n (i : Fin n) → expand (env (ctx n)) (magnitude i) ≡ var (magnitude i)
stays (suc n) first = refl
stays (suc n) (next i) = cong (ren suc) (stays n i)

sameVariable : ∀ {i j} → var i ≈ var j → i ≡ j
sameVariable {i} {j} eq with decompose (variableHead i) (variableHead j) eq
... | bound _ = refl

sameSite : ∀ n (i j : Fin n) → In (env (ctx n)) (var (magnitude i)) (var (magnitude j)) → i ≡ j
sameSite n i j eq with expanded eq
... | q rewrite stays n i | stays n j = same-index i j (sameVariable q)

open Read using (tag; term)

rigid : ∀ n k → expand (env Γ) (tag n k) ≡ var (tag n k)
rigid n (text _) = refl
rigid n (bytes _) = refl
rigid n (natural _) = refl
rigid n (local _) = refl

-- To compare tags, the payloads may be arbitrary terms.
heads : ∀ n i j {x y} → expand (env Γ) i ≡ var i → expand (env Γ) j ≡ var j →
        In (env (ctx n)) (App (up n (instanceAt i)) x) (App (up n (instanceAt j)) y) → i ≡ j
heads zero i j p q e with expanded e
... | h rewrite p | q with decompose (K.four i) (K.four j) h
...   | argument (argument (argument (argument (bound _) _) _) _) _ = refl
heads (suc n) i j p q e with substIn (single (U 0)) (supply (U 0)) e
... | h rewrite dropRaised (U 0) (up n (instanceAt i))
              | dropRaised (U 0) (up n (instanceAt j)) = heads n i j p q h

matching : ∀ n a b → tag n a ≡ tag n b → In (env (ctx n)) (term n a) (term n b) → a ≡ b
matching n (text xs) (text ys) refl e = cong (Sites.rename (λ ()))
  (K.reflect (left xs) (left ys) (oldEq n {instanceAt 15}
    {sequence points (textTrees xs)} {sequence points (textTrees ys)} e))
matching n (bytes xs) (bytes ys) refl e = cong (Sites.rename (λ ()))
  (K.reflect (right xs) (right ys) (oldEq n {instanceAt 13}
    {sequence D.octet (byteTrees xs)} {sequence D.octet (byteTrees ys)} e))
matching n (natural a) (natural b) refl e = cong natural
  (sameCount a b (lastArgument (K.three 14) (K.three 14) (oldEq n {instanceAt 14} {count a} {count b} e)))
matching n (local i) (local j) refl e = cong local
  (sameSite n i j (lastArgument (siteRigid n) (siteRigid n) e))

reflect : ∀ n a b → In (env (ctx n)) (term n a) (term n b) → a ≡ b
reflect n a b e = matching n a b
  (heads n (tag n a) (tag n b) (rigid n a) (rigid n b) e) e

preserve : ∀ n a b → a ≡ b → In (env (ctx n)) (term n a) (term n b)
preserve n a .a refl = raw equal

sameIndex : ∀ {n} (i j : Fin n) → Decide (i ≡ j)
sameIndex i j = mapDecision (same-index i j) (cong magnitude) (natEq (magnitude i) (magnitude j))

compare : ∀ n a b → Decide (In (env (ctx n)) (term n a) (term n b))
compare n a b = mapDecision (preserve n a b) (reflect n a b) (Compare.equal sameIndex a b)

-- This comparison assumes a verified origin for each binder. It cannot authenticate the table.
module Bindings {L : Set} (n : Nat) (same : (x y : L) → Decide (x ≡ y)) (origin : Fin n → L) where
  module A = Compare (sameIndex {n})
  module B = Compare same
  module Transfer = Sites.Linking sameIndex same origin
  read = Sites.rename origin

  Agrees = ∀ a b → A.answer (compare n a b) ≡ B.answer (B.equal (read a) (read b))

  mapped : ∀ a b → A.answer (compare n a b) ≡ A.answer (A.equal a b)
  mapped a b with A.equal a b
  ... | yes _ = refl
  ... | no _ = refl

  sufficient : Sites.Injective origin → Agrees
  sufficient inj a b = mapped a b ∙ Transfer.sufficient inj a b

  necessary : Agrees → Sites.Injective origin
  necessary ok = Transfer.necessary (λ a b → sym (mapped a b) ∙ ok a b)

module Cases where
  open import Agda.Builtin.Bool using (true; false)
  open import LocalSiteReplay using (Anchor; module Owner; brand) renaming (first to site)
  open import RecordFieldComparison using (done)
  import SiteBindings as Checked
  open Owner Nat Nat Anchor

  origin : Fin 2 → Origin
  origin first = at 3 7 (brand site) site
  origin (next first) = at 4 7 (brand site) site

  module T = Bindings 2 Checked.sameOrigin origin

  distinct : Sites.Injective origin
  distinct {first} {first} _ = refl
  distinct {first} {next first} ()
  distinct {next first} {first} ()
  distinct {next first} {next first} _ = refl

  all : T.Agrees
  all = T.sufficient distinct

  -- Two private numbers refer to the same site, so use the same binder for both.
  alias : Checked.Keys.Copies.supply 1 ≡ done (origin first)
  alias = refl

  direct : Checked.Keys.Copies.supply 0 ≡ done (origin first)
  direct = refl

  module Duplicate = Bindings 2 Checked.sameOrigin (λ _ → origin first)

  cannotSplit : Duplicate.Agrees → Empty
  cannotSplit ok with Duplicate.necessary ok {first} {next first} refl
  ... | ()

  twoNumbers : T.A.answer (compare 2 (natural 1) (natural 2)) ≡ false
  twoNumbers = refl

  sameNumber : T.A.answer (compare 2 (natural 2) (natural 2)) ≡ true
  sameNumber = refl

  differentTags : T.A.answer (compare 2 (natural 0) (local first)) ≡ false
  differentTags = refl
