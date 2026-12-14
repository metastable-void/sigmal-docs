{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module OctetKeys where

open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import Agda.Builtin.Nat using (_+_)
open import FunctionTerms
open import FunctionTyping using (Context; param; _⊢_∶_)
open import FamilyConstructors using (Result; ready; _>>=_; mapList) renaming (invalid to bad)
open import RecordFieldComparison using (done; Attempt; invalid; pending)
open import NumberDeclarations using (numbers; natKey)
open import ResolvedKeyConversion using (up)
open import KeyPayloads using (zeros; instanceAt; value)
import InterfaceSubstitution as I
open import FunctionChecking using (Judgment; yes; no; incomplete; module ReplayEvidence)
import FinEncoding as F
import DigitCases as D
open import FunctionConversion using (stay)
open import FunctionNormalization using (outcome; accepted; module WithBudget)
open import OptionWire using (Fin; Byte)
open import OctetEncoding using (Digits; low; increase)
open import KeyPayloadTyping using (module Literals)
open import IntegerConversions using (magnitude)
import DigitCalculation as C
open import SiteRenaming using (shift)
open import FiniteSums using (octet)

checked : Σ Context λ Γ → numbers ≡ done (ready Γ)
checked = _ , refl

-- Introduce a fresh site for Fin, then the derived digit eliminator.
prefix = param (param (fst checked) (var 14)) (up 15 (sub (I.images D.slots) D.elim))
brand = App (up 16 (instanceAt 12)) (var 1)

move : Ren
move zero = zero
move (suc i) = 16 + i

-- The bump function and the zero value share all the constructor slots.
values = ren move (D.bump 8) ∷ ren move (D.literal 8 (zeros 8)) ∷ ren move (D.type 8) ∷
         App (var 3) (up 12 natKey) ∷ var 2 ∷ brand ∷ var 11 ∷ []
images = I.images values

-- Retain Fin, First, Next and the generated eliminator. Substitute the
-- seven outer dependencies under the preceding declarations in order.
under : Nat → Sub
under zero = images
under (suc n) = liftS inner (under n)

args = var 0 ∷ var 1 ∷ var 2 ∷ var 3 ∷ mapList (up 4) values
σ = I.images args

target : Context → Result Context
target (param (param (param (param _ f) a) b) e) =
  let family = param prefix (sub images f)
      first = param family (sub (under 1) a)
      next = param first (sub (under 2) b)
  in ready (param next (sub (under 3) e))
target _ = bad

get : Result Context → Context
get (ready Δ) = Δ
get _ = FunctionTyping.nil

src = F.R.prepare >>= F.Client.instantiate >>= λ c → ready (F.Client.Instance.context c)
source = get src
client = get (target source)

-- Check both declarations succeeded before using their contexts below.
present : Result Context → Result I.Verdict
present (ready _) = ready I.passes
present _ = bad

generated : present (src >>= target) ≡ ready I.passes
generated = refl

obtain : ∀ {P : Set} (a : Attempt P) → I.verdict a ≡ I.passes → P
obtain (done p) _ = p
obtain invalid ()
obtain pending ()

-- Keep the typing derivation so a client can apply the checked function.
install = I.replayInterface 8 source client F.claim F.fold args
acceptedFold : I.verdict install ≡ I.passes
acceptedFold = refl

evidence : ∀ {E Γ A t} (j : Judgment E (ReplayEvidence.Interface Γ A t)) →
           outcome j ≡ accepted → ReplayEvidence.Interface Γ A t
evidence (yes i) _ = i
evidence (no _) ()
evidence (incomplete _) ()

term : ∀ {E Γ A t} (j : Judgment E (ReplayEvidence.Interface Γ A t)) →
       outcome j ≡ accepted → Γ ⊢ t ∶ A
term j p = ReplayEvidence.Interface.resultTerm (evidence j p)

interface = obtain install acceptedFold
clientValid = ReplayEvidence.Interface.contextOK interface

installed : client ⊢ sub σ F.fold ∶ sub σ F.claim
installed = ReplayEvidence.Interface.resultTerm interface

-- Transport both endpoints of a digit computation into the Fin client.
placed : Term → Term
placed t = up 4 (ren move t)

data Gives : Term → Digits 8 → Set where
  translated : ∀ {t d} → t C.↝ D.literal 8 d → Gives (placed t) d

start : Gives (σ 5) (zeros 8)
start = translated {D.literal 8 (zeros 8)} (C.ordinary (stay _))

advance : ∀ {t d} → Gives t d → Gives (App (σ 4) t) (low 8 (increase 8 d))
advance (translated {t} {d} p) = translated {App (D.bump 8) t}
  (C.argument p C.then C.step 8 d)

zeroInPrefix = App (var 4) (up 12 natKey)
zeroNat = up 4 zeroInPrefix

checkedZero : outcome (WithBudget.replay 8 prefix (var 2) zeroInPrefix) ≡ accepted
checkedZero = refl

folded : ∀ {n} (i : Fin n) → F.Calculation._↝_ σ zeroNat
           (F.Calculation.call σ zeroNat i) (F.Calculation.repeat σ zeroNat (magnitude i))
folded i = F.Calculation.computes σ zeroNat i

agrees : ∀ (i : Byte) → Gives (F.Calculation.repeat σ zeroNat (magnitude i)) (fst (Literals.byte i))
agrees i = F.Calculation.WithDigits.byte σ zeroNat Gives start advance i

-- The reader's tree is in the original key context, before the added declarations.
sameTarget : ∀ d → placed (D.literal 8 d) ≡ up 20 (value octet d)
sameTarget d =
  let t = value octet d
  in cong (up 4) (renRen move suc (λ i → 16 + i) (λ _ → refl) t ∙ shift 16 t)
