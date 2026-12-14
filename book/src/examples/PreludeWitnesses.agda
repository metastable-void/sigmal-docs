{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module PreludeWitnesses where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Maybe using (just)
open import RawTerms true
open import RawTyping true
open import RawConversion true using (U)
open import RawEquality true using (termEq; yes; no)
open import RawDefinitions true using (Body; newest; pastVar; pastDef; unfold; reverse)
open import TargetEmbedding using (embed)
open import ResolvedKeyConversion using (count; number)
open import PreludeExports using (before; module R)
open import PreludeSites using (depth; prefix)
import PreludeRationals as P
import FunctionEmbedding as E
import KeyPayloadTyping as K
import SiteWitnesses as W

-- Turning a parameter into a definition preserves its position and all earlier equations.
data Adds : Context → Context → Set where
  same : ∀ {Γ} → Adds Γ Γ
  keep : ∀ {Γ Δ A} → Adds Γ Δ → Adds (param Γ A) (param Δ A)
  give : ∀ {Γ Δ A v} → Adds Γ Δ → Adds (param Γ A) (local Δ A v)
  defined : ∀ {Γ Δ A v} → Adds Γ Δ → Adds (local Γ A v) (local Δ A v)

position : ∀ {Γ Δ i A} → Adds Γ Δ → Lookup Γ i A → Lookup Δ i A
position same p = p
position (keep a) hereP = hereP
position (keep a) (skipP p) = skipP (position a p)
position (give a) hereP = hereD
position (give a) (skipP p) = skipD (position a p)
position (defined a) hereD = hereD
position (defined a) (skipD p) = skipD (position a p)

equation : ∀ {Γ Δ i v} → Adds Γ Δ → Body (env Γ) i v → Body (env Δ) i v
equation same p = p
equation (keep a) (pastVar p) = pastVar (equation a p)
equation (give a) (pastVar p) = pastDef (equation a p)
equation (defined a) newest = newest
equation (defined a) (pastDef p) = pastDef (equation a p)

asAssignment : ∀ {Γ Δ} → Adds Γ Δ → Assigns Γ Δ var
Assigns.typed (asAssignment a) {A = A} p rewrite subId var (λ _ → refl) A = variable′ (position a p)
Assigns.equations (asAssignment a) {v = v} p rewrite subId var (λ _ → refl) v = unfold (equation a p)

transfer : ∀ {Γ Δ t A} → Adds Γ Δ → Γ ⊢ t ∶ A → Δ ⊢ t ∶ A
transfer {t = t} {A} a p with substitute (asAssignment a) p
... | q rewrite subId var (λ _ → refl) t | subId var (λ _ → refl) A = q

-- A proof may expose Count as the meaning of X. Clients cannot do this.
root = local (E.context W.Δ) (U 0) (embed W.countType)
base : Adds (E.context K.Γ) root
base = give same
baseOK : Valid root
baseOK = local✓ (E.valid {Γ = W.Δ} (W.prefix (ResolvedKeyConversion.valid 0)))
                (universe′ 0) (E.typed {Γ = W.Δ} W.formed)

initial : ∀ i → root ⊢ embed (count i) ∶ var 0
initial i = convert (transfer base (E.typed {Γ = K.Γ} (number i)))
  (variable′ hereD) (reverse (unfold newest))

-- The site type X is n entries back. Its witness numeral must cross the same n entries.
code : Nat → Nat → Term
code zero i = embed (count i)
code (suc n) i = ren suc (code n i)

extend : Nat → Nat → Term → Context → Context
extend n i A Γ with termEq A (var n)
... | yes _ = local Γ A (code n i)
... | no _ = param Γ A

fill : (Nat → Nat) → Nat → Nat → Context → Context
fill advance zero _ _ = root
fill advance (suc n) i nil = nil
fill advance (suc n) i (param Γ A) = extend n i A (fill advance n (advance i) Γ)
fill advance (suc n) i (local Γ A v) = local (fill advance n (advance i) Γ) A v

record Ready (n : Nat) (Γ Δ : Context) : Set where
  pattern
  constructor ready
  field
    adds : Adds Γ Δ
    valid : Valid Δ
    numeral : ∀ i → Δ ⊢ code n i ∶ var n
open Ready

under : ∀ n i A {Γ Δ l} → Ready n Γ Δ → Γ ⊢ A ∶ U l →
        Ready (suc n) (param Γ A) (extend n i A Δ)
under n i A (ready a g c) p with termEq A (var n)
... | yes refl = ready (give a) (local✓ g (transfer a p) (c i)) (λ j → renameTyped weakenD (c j))
... | no _ = ready (keep a) (param✓ g (transfer a p)) (λ j → renameTyped weakenP (c j))

install : ∀ advance n i Γ → before n Γ ≡ just (E.context K.Γ) → Valid Γ → Ready n Γ (fill advance n i Γ)
install advance zero i Γ refl g = ready base baseOK initial
install advance (suc n) i (param Γ A) eq (param✓ g p) = under n i A (install advance n (advance i) Γ eq g) p
install advance (suc n) i (local Γ A v) eq (local✓ g p q) with install advance n (advance i) Γ eq g
... | ready a h c = ready (defined a) (local✓ h (transfer a p) (transfer a q)) (λ j → renameTyped weakenD (c j))

-- Count entries from the end, assigning each site its own position.
target = fill suc depth 0 P.Δ
supplied = install suc depth 0 P.Δ prefix P.envOK
formed : Valid target
formed = valid supplied
exports : target ⊢ P.prelude ∶ R.row
exports = transfer (adds supplied) P.exports

-- After expansion, only the key prefix occurs in these terms. The raw substitution
-- lowers those indices for the comparison proof. Clients never receive it.
open import Agda.Builtin.Nat using (_-_)
open import RawDefinitions true using (expand; In; fullExpansion; substAll)
open import RawExchange true using (Converts)
open import PreludeSites using (Role; binder; key; natural; signed; rational; boolean;
  singleton; unit; text; bytes; terminated; sequence; bounded; copy)
import FunctionTerms as F
import LocalDefinitions as D
import FunctionConversion as C
import FunctionTyping as T
import ResolvedKeyConversion as V

lower : Sub
lower i = var (i - depth)

-- Keep later uses of a checked key from expanding the whole prelude again.
abstract
  meanings : Sub
  meanings = expand (env target)

unfoldKey : Term → Term
unfoldKey t = sub lower (sub meanings t)

atSite : Role → F.Term
atSite r = F.App (W.appliedTag 12) (count (binder r))

open import KeyPayloads using (instanceAt; carrier; seq)
import FiniteSums as Layout
open import Agda.Builtin.Nat using (_+_)

-- Prove the scalar and byte cases once for every finite layout.
abstract
  layout : ∀ a → unfoldKey (embed (F.ren (λ j → depth + j) (carrier a))) ≡ embed (carrier a)
  layout Layout.single = refl
  layout (Layout.double a) = cong₂ App refl (layout a)
  layout (Layout.plus a b) = cong₂ App (cong₂ App refl (layout a)) (layout b)

  listAt : ∀ a → unfoldKey (embed (F.ren (λ j → depth + j) (seq (carrier a)))) ≡ embed (seq (carrier a))
  listAt a = cong₂ App refl (layout a)

  localAt : unfoldKey (var (depth + 12)) ≡ var 12
  localAt = refl

  siteType : unfoldKey (var depth) ≡ var 22
  siteType = refl

  payloadAt : ∀ r → unfoldKey (var (binder r)) ≡ embed (count (binder r))
  payloadAt natural = refl
  payloadAt signed = refl
  payloadAt rational = refl
  payloadAt boolean = refl
  payloadAt singleton = refl
  payloadAt unit = refl
  payloadAt text = refl
  payloadAt bytes = refl
  payloadAt terminated = refl
  payloadAt sequence = refl
  payloadAt bounded = refl
  payloadAt copy = refl

  wrapperAt : unfoldKey (var 19) ≡ var 0
  wrapperAt = refl

  view : ∀ {t u a b} → unfoldKey t ≡ embed a → unfoldKey u ≡ embed b →
         In (env target) t u → D.In (T.env K.Γ) a b
  view {a = a} {b} p q h = D.raw (E.reflect a b (move p q (substAll lower (fullExpansion h))))
    where
      move : ∀ {t u v w} → t ≡ v → u ≡ w → Converts t u → Converts v w
      move refl refl z = z

headAt : unfoldKey (embed (F.ren (λ j → depth + j) (instanceAt 12))) ≡ embed (W.appliedTag 12)
headAt = cong₂ App (cong₂ App (cong₂ App localAt (listAt (Layout.plus Layout.lower Layout.upper)))
  (listAt Layout.octet)) siteType

checked : ∀ r → unfoldKey (key (binder r)) ≡ embed (atSite r)
checked r = cong₂ App headAt (payloadAt r)

samePayload : ∀ r s → D.In (T.env K.Γ) (atSite r) (atSite s) → binder r ≡ binder s
samePayload r s e = last (W.parts 12 12 refl refl e)
  where
    last : C.Both (12 ≡ 12) (D.In (T.env K.Γ) (count (binder r)) (count (binder s))) → binder r ≡ binder s
    last (C.both _ equal) = V.sameCount (binder r) (binder s) equal

uniqueSite : ∀ r s → In (env target) (key (binder r)) (key (binder s)) → binder r ≡ binder s
uniqueSite r s e = samePayload r s
  (view {key (binder r)} {key (binder s)} {atSite r} {atSite s} (checked r) (checked s) e)

-- These are the actual successful lookups for the fixed resolver fixture.
import PreludeOrigins as O
open import RecordFieldComparison using (Result; done)
open import LocalSiteReplay using (module Owner; Anchor)
open Owner Nat Nat Anchor using (Origin)
open import ClosedSymbols using (doneValue)
open import RawConversion true using (equal; Empty)
open import RawDefinitions true using (raw; fromFull; equality)
open import RawExchange true using (reduces)

decoded : Role → Result Nat Origin
decoded r = O.N.load (O.producer 3) O.table (O.slot r)

success : ∀ r → decoded r ≡ done (O.expected r)
success r = select (O.resolved r)
  where
    select : O.Original.Linked r (O.slot r) (O.expected r) → decoded r ≡ done (O.expected r)
    select (C.both _ (C.both _ p)) = p

KeyEqual : Role → Role → Set
KeyEqual r s = In (env target) (key (binder r)) (key (binder s))

sameOrigin : ∀ r s → KeyEqual r s → decoded r ≡ decoded s
sameOrigin r s e = (success r ∙ cong done found) ∙ sym (success s)
  where found = O.preserve {r} {s} (O.matched r) (O.matched s) (uniqueSite r s e)

-- A shared origin selects the same binder even before we supply any witnesses.
sameKey : ∀ r s → decoded r ≡ decoded s → KeyEqual r s
sameKey r s p = raw (equality (cong key sameBinder))
  where
    found = doneValue ((sym (success r) ∙ p) ∙ success s)
    sameBinder = O.reflect {r} {s} (O.matched r) (O.matched s) found

-- Giving every site zero preserves typing but merges CString with its copy.
module Collision where
  allZero = fill (λ i → i) depth 0 P.Δ
  suppliedZero = install (λ i → i) depth 0 P.Δ prefix P.envOK
  validZero : Valid allZero
  validZero = valid suppliedZero
  stillChecks : allZero ⊢ P.prelude ∶ R.row
  stillChecks = transfer (adds suppliedZero) P.exports
  collapsed : In (env allZero) (key (binder terminated)) (key (binder copy))
  collapsed = fromFull (reduces equal)
  differentOrigins : decoded terminated ≡ decoded copy → Empty
  differentOrigins ()

-- Exposing this interpretation to clients would change type comparison.
identified : In (env target) (var depth) (var 74)
identified = fromFull (reduces equal)

formerlyDistinct : In (env P.Δ) (var depth) (var 74) → Empty
formerlyDistinct e = impossible (V.sameVariable (E.reflect (F.var depth) (F.var 74) (fullExpansion e)))
  where
    impossible : depth ≡ 74 → Empty
    impossible ()

module CString where
  open import PreludeExports using (module Client; module Standard; earlier; shift)
  open import PreludeSites using (row; branded)
  open import RawConversion true using (_⇒_; step)
  open import RawDefinitions true using (trans)
  open import RawPreservation true using (appEq)
  open import NeutralConversion using (lastArgument)
  open import ByteArguments using (raise)
  open import RationalClient using (fieldAt)
  import PreludeLink as L
  import CStringFamily as CS
  import CStringLiteral as Literal
  import StringKeyAdapter as Adapter

  projected = Get on 9 P.prelude
  read : projected ⇒ branded (row terminated)
  read = fieldAt 9 refl

  fieldOK : P.Δ ⊢ projected ∶ U 0
  fieldOK = substitute (assignParam {A = R.row} Adapter.Link.vacant P.exports)
    (R.checked Client.Γ (U 0) (Get on 9 (var 0)) refl)

  -- Link the genuine literals and the test copy with the same substitutions.
  linked : F.Term → Term
  linked t = sub (P.move 33) (sub (shift 17) (embed t))
  link : ∀ {t A} → L.target T.⊢ t ∶ A → P.Δ ⊢ linked t ∶ linked A
  link p = substitute (P.assign 33 Standard.A.dst refl)
    (substitute (earlier 17 Standard.A.dst {E.context L.target} refl) (E.typed {Γ = L.target} p))

  encoded : Literal.CString → Term
  encoded s = linked (F.ren L.move (CS.encode s))

  accepts : ∀ s → P.Δ ⊢ encoded s ∶ projected
  accepts s = convert (link (L.literal s)) fieldOK (reverse (raw (step read)))

  acceptsWithSites : ∀ s → target ⊢ encoded s ∶ projected
  acceptsWithSites s = transfer (adds supplied) (accepts s)

  copiedEnd = linked (F.App (F.var 1) L.second)
  copied : P.Δ ⊢ copiedEnd ∶ branded (row copy)
  copied = link {F.App (F.var 1) L.second} {L.copyType}
    (T.apply′ (T.variable′ (T.skipP T.hereP))
      (T.renameTyped L.preserves (raise 3 CS.Standard.Δ {CS.Γ} refl CS.other)))

  -- In raw conversion, lowering sends every index below depth to zero.
  -- We use only the argument equality recovered from this common head.
  separate : In (env target) (branded (row terminated)) (branded (row copy)) → Empty
  separate h = impossible (samePayload terminated copy
    (lastArgument (C.variableHead 0) (C.variableHead 0) heads))
    where
      asApp : Role → F.Term
      asApp r = F.App (F.var 0) (atSite r)
      expanded : ∀ r → unfoldKey (App (var 19) (key (binder r))) ≡ embed (asApp r)
      expanded r = cong₂ App wrapperAt (checked r)
      heads : D.In (T.env K.Γ) (asApp terminated) (asApp copy)
      heads = view {branded (row terminated)} {branded (row copy)}
        {asApp terminated} {asApp copy} (expanded terminated) (expanded copy) h
      impossible : binder terminated ≡ binder copy → Empty
      impossible ()

  rejectWithSites : target ⊢ copiedEnd ∶ projected → Empty
  rejectWithSites p = separate (trans (reverse (raw (step read)))
    (unique {Γ = target} {t = copiedEnd} {A = projected} {B = branded (row copy)}
      p (transfer (adds supplied) copied)))

  reject : P.Δ ⊢ copiedEnd ∶ projected → Empty
  reject p = rejectWithSites (transfer (adds supplied) p)

  merged : In (env Collision.allZero) (branded (row terminated)) (branded (row copy))
  merged = appEq (raw equal) Collision.collapsed

  acceptedOnCollision : Collision.allZero ⊢ copiedEnd ∶ projected
  acceptedOnCollision = convert (transfer (adds Collision.suppliedZero) copied)
    (transfer (adds Collision.suppliedZero) fieldOK)
    (trans (reverse merged) (reverse (raw (step read))))
