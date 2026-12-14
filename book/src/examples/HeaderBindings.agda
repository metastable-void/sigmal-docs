{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module HeaderBindings where

open import Agda.Builtin.Bool using (true; false)
open import FunctionTerms
open import FunctionConversion using (U; Both; both)
open import FunctionChecking using (Decide)
open import FunctionTyping using (Context; param; env; Assigns; underP; substitute; _⊢_∶_)
open import FunctionBinders using (Header; signature; result; bind)
open import FunctionNormalization using (natEq; termEq)
open import FamilyComparison using (module Declarations)
open import FamilyConstructors using (Result; ready; invalid; unfinished; unavailable; _>>=_;
                                      replayCore; family; Callables)
open import ClosedSymbols using (Input; local; bytes)
open import UniformFieldLevels using (standard; shared; z; normal)
open import RecordKeyReplay using () renaming (fieldAt to at)
import LocalDefinitions as D
import InterfaceSubstitution as Transfer
import RecordFieldComparison as Attempt
import IntegerProfile as P
open Declarations (Input Nat)

-- Form 20 under Nat, Zero, S, u, len. Expand in those coordinates first.
data Fragment : Set where
  ordinary : Term → Fragment
  numeral : Nat → Fragment
  apply : Fragment → Fragment → Fragment
  bindAt : Fragment → Fragment → Fragment → Fragment

build : Term → Term → Nat → Term
build Z S zero = Z
build Z S (suc n) = App S (build Z S n)

-- The count refers to the profile's constructors even inside local definitions.
sub-build : ∀ σ Z S n → sub σ (build Z S n) ≡ build (sub σ Z) (sub σ S) n
sub-build σ Z S zero = refl
sub-build σ Z S (suc n) = cong (App (sub σ S)) (sub-build σ Z S n)

literalAt : ∀ {Δ σ} → Assigns standard Δ σ → ∀ n → Δ ⊢ build (σ 1) (σ 0) n ∶ σ 2
literalAt {σ = σ} p n rewrite sym (sub-build σ (var 1) (var 0) n) = substitute p (typed n)
  where
    open import FunctionTyping using (variable′; skipP; hereP; apply′)
    typed : ∀ n → standard ⊢ build (var 1) (var 0) n ∶ var 2
    typed zero = variable′ (skipP hereP)
    typed (suc m) = apply′ {B = var 3} (variable′ hereP) (typed m)

expand : Term → Term → Fragment → Term
expand Z S (ordinary t) = t
expand Z S (numeral n) = build Z S n
expand Z S (apply f a) = App (expand Z S f) (expand Z S a)
expand Z S (bindAt A v t) =
  Let (expand Z S A) (expand Z S v) (expand (ren suc Z) (ren suc S) t)

-- Zero takes the brand. Successor takes the brand and a predecessor.
private
  open import FunctionConversion using (_≈_; variableHead; applied; back)
  open import NeutralConversion using (decompose) renaming (argument to argEq)

  atBrand : Nat → Term
  atBrand i = App (var i) (var 0)

  countAt : ∀ i j m n → build (atBrand i) (atBrand j) m ≈ build (atBrand i) (atBrand j) n → m ≡ n
  countAt i j zero zero _ = refl
  countAt i j zero (suc n) eq
    with decompose (applied (variableHead i)) (applied (applied (variableHead j))) eq
  ... | argEq () _
  countAt i j (suc m) zero eq = sym (countAt i j zero (suc m) (back eq))
  countAt i j (suc m) (suc n) eq
    with decompose (applied (applied (variableHead j))) (applied (applied (variableHead j))) eq
  ... | argEq _ p = cong suc (countAt i j m n p)

  uniqueCount : ∀ {Γ} i j → sub (D.expand Γ) (atBrand i) ≡ atBrand i →
                sub (D.expand Γ) (atBrand j) ≡ atBrand j → ∀ m n →
                D.In Γ (build (atBrand i) (atBrand j) m) (build (atBrand i) (atBrand j) n) → m ≡ n
  uniqueCount {Γ} i j zEq sEq m n eq with D.expanded eq
  ... | p rewrite sub-build (D.expand Γ) (atBrand i) (atBrand j) m
                | sub-build (D.expand Γ) (atBrand i) (atBrand j) n | zEq | sEq = countAt i j m n p

record Bindings : Set where
  constructor bindings
  field
    Δ : Context
    σ : Sub
    fits : Assigns standard Δ σ
    countUnique : ∀ m n → D.In (env Δ) (build (σ 1) (σ 0) m) (build (σ 1) (σ 0) n) → m ≡ n

  -- Lift the assignment through u and len without changing their order.
  header = param (param Δ (σ 2)) (ren suc (σ 2))
  move = liftS inner (liftS inner σ)

  preserves : ∀ {t T} → param shared (var 3) ⊢ t ∶ T → header ⊢ sub move t ∶ sub move T
  preserves = substitute (underP (var 3) (underP (var 2) fits))

require : ∀ {A : Set} → Attempt.Attempt A → Result A
require (Attempt.done a) = ready a
require Attempt.invalid = invalid
require (Attempt.stopped _) = unfinished

-- Oldest first: Sym, D, the two constructors in declaration order, b : Sym.
-- The images for the abstract context are newest first: S b, Zero b, D b.
install : Context → Term → Term → P.Role → Result Bindings
install self a b role = order role
  where
    Δ = param (param (param self a) (ren suc b)) (var 3)
    pair : ∀ i j → sub (D.expand (env Δ)) (atBrand i) ≡ atBrand i →
           sub (D.expand (env Δ)) (atBrand j) ≡ atBrand j → Result Bindings
    pair i j p q =
      let xs = atBrand j ∷ atBrand i ∷ atBrand 3 ∷ [] in
      require (Transfer.assignment 0 standard Δ xs) >>= λ ok →
      ready (bindings Δ (Transfer.images xs) ok (uniqueCount {env Δ} i j p q))
    order : P.Role → Result Bindings
    order P.zeroK = pair 2 1 refl refl
    order P.succK = pair 1 2 refl refl
    order _ = invalid

-- Matching the types alone lets the identity function stand in for successor.
module OnlyTypes where
  open import FunctionConversion using (step; beta; atom)
  open import FunctionTyping using (assignParam; lambda; variable′; hereP; skipP)

  σ = Transfer.images (Lam (var 2) (var 3) (var 0) ∷ var 1 ∷ var 2 ∷ [])
  typed : Assigns standard standard σ
  typed = assignParam (assignParam (assignParam Transfer.emptyAssignment type) (variable′ (skipP hereP)))
    (lambda type (variable′ (skipP (skipP (skipP hereP)))) (variable′ hereP))
    where
    type : standard ⊢ var 2 ∶ U 0
    type = variable′ (skipP (skipP hereP))

  collapse : D.In (env standard) (build (σ 1) (σ 0) 1) (build (σ 1) (σ 0) 0)
  collapse = D.raw (step (beta atom atom))

-- Resolution supplies the family applied to this brand reference.
module WithSites {Site : Set} (same : (x y : Site) → Decide (x ≡ y))
                 (target : P.Carrier → Site) (load : Nat → Attempt.Attempt Site)
                 (brand : Input Nat) where
  module Roles = P.FromInterface same target P.profile load

  -- Keep the brand equality with the assignment that used it.
  Certified = Both Bindings (ClosedSymbols.replay load brand ≡ Attempt.done (local (target P.natural)))

  check : Header → Input Nat → Input Nat → Callables → Result Certified
  check h k l (family n (a ∷ b ∷ []))
    with Roles.matches 0 P.natural brand n (signature h) (at k a ∷ at l b ∷ []) in ok
  ... | Attempt.invalid = invalid
  ... | Attempt.stopped _ = unfinished
  ... | Attempt.done false = invalid
  ... | Attempt.done true = require (Roles.role P.natural k) >>= install self a b >>= λ bindings′ →
    ready (both bindings′ (Roles.recognized 0 P.natural brand n (signature h) (at k a ∷ at l b ∷ []) ok))
    where
      self = param (P.outer P.natural) (signature h)
  check _ _ _ _ = invalid

  certify : Declaration → Result Certified
  certify (coreDecl h n (keyed k a ∷ keyed l b ∷ [])) =
    replayCore 0 (P.outer P.natural) h n (a ∷ b ∷ []) >>= check h k l
  certify (coreDecl _ _ _) = invalid
  certify (decl _ _) = unavailable

  resolve : Declaration → Result Bindings
  resolve d = certify d >>= λ { (both b _) → ready b }

  confirmed : ∀ d {b} → resolve d ≡ ready b → Certified
  confirmed d accepted with certify d | accepted
  ... | invalid | ()
  ... | unfinished | ()
  ... | unavailable | ()
  ... | ready cert | _ = cert

  -- Storage compares levels in the original context. The second check
  -- normalizes with the actual family and constructors in scope.
  inHeader : Declaration → Fragment → Result Term
  inHeader declaration t = resolve declaration >>= λ _ → ready (expand z (var 2) t)

  inFamily : Declaration → Nat → Fragment → Result Term
  inFamily declaration fuel t = resolve declaration >>= λ b →
    normal fuel (Bindings.header b) (Bindings.move b 4) (sub (Bindings.move b) (expand z (var 2) t))

module Import = WithSites natEq P.site P.load
open Import public using (resolve; inHeader; inFamily)

zeroCase = result (App (var 1) (var 0))
stepCase = bind (App (var 1) (var 0)) (result (App (var 2) (var 1)))
natHeader = bind (var 0) (result (U 0))
Z = keyed (P.spell "Zero") zeroCase
S = keyed (P.spell "S") stepCase
numbers = coreDecl natHeader 1 (Z ∷ S ∷ [])
reversed = coreDecl natHeader 1 (S ∷ Z ∷ [])
swapped = coreDecl natHeader 1 (keyed (P.spell "Zero") stepCase ∷ keyed (P.spell "S") zeroCase ∷ [])
byteKey = coreDecl natHeader 1 (Z ∷ keyed (bytes (83 ∷ [])) stepCase ∷ [])

readAt : Nat → Fragment → Result Term
readAt slot = inHeader (local slot) numbers

as-written : inFamily (local 1) numbers 0 (numeral 1) ≡ ready (App (App (var 3) (var 2)) (App (var 4) (var 2)))
as-written = refl

exchanged : inFamily (local 2) reversed 0 (numeral 1) ≡ ready (App (App (var 4) (var 2)) (App (var 3) (var 2)))
exchanged = refl

wrong-role : inFamily (local 1) swapped 0 (numeral 1) ≡ invalid
wrong-role = refl

wrong-tag : inFamily (local 1) byteKey 0 (numeral 1) ≡ invalid
wrong-tag = refl

-- Tele's result and two varying arguments in the original constructor scopes.
-- The reader checks End, More's result, the type of k and the index of the tail.
module Tele where
  open import Agda.Builtin.Maybe using (just; nothing)
  open import Agda.Builtin.Sigma using (Σ; _,_; fst)
  open import FunctionChecking using (yes; no; LetParts; letParts)
  open import ConstructorScope using (smaller)
  open import FamilyConstructors using (fromMaybe)
  open import FunctionConversion using (Empty; universeInjective)
  open import FunctionTyping using (hereP; hereD; variable′; unique)
  open import LocalDefinitions using (expanded)
  import UniformFieldLevels as L
  import CarrierReplay as R
  import LevelModel

  -- Raw binder order after Nat, Zero, S is (u,len), then k, then A.
  data Argument : Set where
    plain : Term → Argument
    letAt : (level value body : Term) → Argument

  data Source : Set where
    source : (level carrier : Term) (child : Argument) → Source

  fields = param (param shared (var 3)) (var 4)

  -- At u = i + 1 a varying height exceeds any fixed annotation i.
  fixedMismatch : ∀ {h Γ i v t T} → L.Fits L.uniform h →
                  Γ ⊢ v ∶ U (L.value h (suc i)) → Γ ⊢ Let (U i) v t ∶ T → Empty
  fixedMismatch {i = i} bound q p =
    L.tooHigh (bound (suc i))
      (universeInjective (expanded (unique q (LetParts.value (letParts p)))))

  -- The same contradiction applies inside X = A → A, even in a discarded binding.
  wrongUse : ∀ {Γ v i t T} →
             R.alias Γ v (suc i) ⊢ Let (U i) (var 0) t ∶ T → Empty
  wrongUse = fixedMismatch {h = L.uniform} (λ n → LevelModel.≤-refl n) (variable′ hereD)

  -- Keep the slots of u and S at 3 and 4, even when we can omit A during checking.
  underA : Nat → L.Height → Term → Result Term
  underA fuel h p with smaller 0 p
  ... | just a = normal fuel fields (var 5) a >>= λ v → ready (ren suc v)
  ... | nothing with L.origin h
  ...   | L.fixed _ = normal fuel (param fields (U (L.value h 0))) (var 6) p
  ...   | L.varying _ with p
  ...     | Let (U _) (var 0) _ = invalid
  ...     | a = R.replay (L.value h 0) fuel fields (var 6) a >>= λ proof →
                ready (R.Uniform.value proof)

  -- Both results pass u and End fixes the length to Zero.
  prefix : Term → Result Nat
  prefix p with termEq p (var 3)
  ... | yes _ = ready 1
  ... | no _ = ready 0

  tail : Nat → L.Height → Term → Result Nat
  tail fuel h p = underA fuel h p >>= prefix

  -- The alias fragment expects the same level as A. Only a direct alias
  -- of A must have that level before we know the initializer's type.
  annotated : Nat → L.Height → Term → Term → Term → Result Nat
  annotated fuel h v body s with termEq s (L.encode 4 (var 3) h)
  ... | no _ with v
  ...   | var zero = invalid
  ...   | _ = unavailable
  annotated fuel h v body s | yes _ with L.origin h
  ...   | L.fixed _ = tail fuel h (R.bind v body (L.value h 0))
  ...   | L.varying _ = R.replayAlias h fuel fields (var 7) v body >>= λ proof →
                        prefix (R.Uniform.value proof)

  argument : Nat → L.Height → Argument → Result Nat
  argument fuel h (plain p) = tail fuel h p
  argument fuel h (letAt s v body) = underA fuel h s >>= annotated fuel h v body

  -- Read t once. Use that height both to bind A and to check storage.
  inspect : Nat → Source → Result (Σ Nat (λ _ → L.Height))
  inspect fuel (source e t p) =
    normal fuel fields (var 5) t >>= λ v →
    fromMaybe (smaller 1 v) >>= λ carrier →
    L.underNat fuel carrier >>= λ h →
    argument fuel h p >>= λ n → ready (n , h)

  split : Nat → Source → Result Nat
  split fuel raw = inspect fuel raw >>= λ result → ready (fst result)

  -- With no parameters End's own result still names the removed u.
  replay : Nat → Source → Result L.Checked
  replay fuel raw@(source e t p) = inspect fuel raw >>= λ where
    (1 , h) → L.underNat fuel e >>= λ level → L.storeType level h
    _ → invalid

  wrongDomain : tail 1 (L.next L.bottom) (App (Lam (U 0) (var 7) (var 4)) (var 0)) ≡ invalid
  wrongDomain = refl

  -- The identity at A can be passed to a function that ignores it and returns u.
  viaIdentity = App (Lam (Pi (var 0) (var 1)) (var 7) (var 4)) (Lam (var 0) (var 1) (var 0))

  fixedCarrier : tail 1 (L.next L.bottom) viaIdentity ≡ ready 1
  fixedCarrier = refl

  openCarrier : tail 1 L.uniform viaIdentity ≡ ready 1
  openCarrier = refl

  acceptsZero : tail 1 L.bottom (Let (U 0) (var 0) (var 4)) ≡ ready 1
  acceptsZero = refl

  needsZero : tail 1 L.uniform (Let (U 0) (var 0) (var 4)) ≡ invalid
  needsZero = refl

  productNeedsZero : tail 1 L.uniform (Let (U 0) (Pi (var 0) (var 1)) (var 4)) ≡ unavailable
  productNeedsZero = refl

  deltaDomain = Let (U 1) (U 0) (App (Lam (var 0) (var 8) (var 5)) (var 1))

  aliasAtZero : tail 2 L.bottom deltaDomain ≡ ready 1
  aliasAtZero = refl

  aliasNeedsZero : tail 2 L.uniform deltaDomain ≡ unavailable
  aliasNeedsZero = refl

  throughProduct : tail 1 (L.next L.uniform) viaIdentity ≡ ready 1
  throughProduct = refl

  -- Nat -> Nat still lives at zero in the scope of A.
  fixedProduct = Let (Pi (var 0) (var 1)) (Lam (var 0) (var 1) (var 0))
                     (Let (U 0) (Pi (var 7) (var 8)) (var 5))

  fixedSort : tail 2 L.uniform fixedProduct ≡ ready 1
  fixedSort = refl
