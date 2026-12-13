{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordImports where

open import Agda.Builtin.Bool using (true)
open import RawTerms true
open import RawConversion true using (U)
open import RawTyping true using (Context; nil; param; local; env)
open import RawEquality true using (Decide)
open import NestedApplications using (In)
open import NestedTyping using (Valid; nil✓; param✓; local✓; _⊢_∶_; Formed; module Formed; atLevel; convert; unique)
open import NestedChecking using (module Requests; byKey)
open import RawChecking true using (module Using)
open import RecordDecisions using (decide; module Rules)
open Requests using (Plan; prove; refute; require; ask; compareTypes)
open Rules using (checking; infer; formationOf)
open Using.ReplayEvidence In byKey using (Interface)
open Interface using (contextOK; resultTerm; resultType)
open import NestedTransport using (Gives; substitute)
open import RecordAssignments using (start; supply; define)

-- Arguments refer directly to the consumer. Only a parameter consumes
-- an argument. Supplied rules out the two arity errors before use.
images : Context → List Term → Sub
images nil _ = var
images (param Γ A) [] = var
images (param Γ A) (x ∷ xs) = consSub x (images Γ xs)
images (local Γ A v) xs = consSub (sub (images Γ xs) v) (images Γ xs)

data Supplied (Δ : Context) : Context → List Term → Set where
  none : Supplied Δ nil []
  argument : ∀ {Γ A x xs} → Supplied Δ Γ xs → Δ ⊢ x ∶ sub (images Γ xs) A →
             Supplied Δ (param Γ A) (x ∷ xs)
  body : ∀ {Γ A v xs} → Supplied Δ Γ xs → Supplied Δ (local Γ A v) xs

assignment : ∀ {Γ Δ xs} → Valid Γ → Valid Δ → Supplied Δ Γ xs → Gives Γ Δ (images Γ xs)
assignment nil✓ d none = start d
assignment (param✓ g _) d (argument a p) = supply d (assignment g d a) p
assignment (local✓ g _ v) d (body a) = define (assignment g d a) v

arguments : ∀ {Γ Δ} → Valid Γ → Valid Δ → ∀ xs → Plan (Supplied Δ Γ xs)
arguments nil✓ d [] = prove none
arguments nil✓ d (_ ∷ _) = refute (λ ())
arguments (param✓ g a) d [] = refute (λ ())
arguments (param✓ g a) d (x ∷ xs) =
  require (arguments g d xs) (λ { (argument w _) → w }) λ w →
  require (checking d (atLevel _ (substitute (assignment g d w) a)) (infer d x))
    (λ { (argument _ p) → p }) λ p → prove (argument w p)
arguments (local✓ g _ _) d xs =
  require (arguments g d xs) (λ { (body w) → w }) λ w → prove (body w)

record Import (Γ : Context) (T t : Term) (Δ : Context) (xs : List Term) (B : Term) : Set where
  constructor accept
  field
    source : Interface Γ T t
    target : Valid Δ
    inputs : Supplied Δ Γ xs
    request : Formed Δ B
    requested : Δ ⊢ sub (images Γ xs) t ∶ B

  translated : Δ ⊢ sub (images Γ xs) t ∶ sub (images Γ xs) T
  translated = substitute (assignment (contextOK source) target inputs) (resultTerm source)

  agrees : In (env Δ) (sub (images Γ xs) T) B
  agrees = unique target translated requested

open Import

-- A checked producer and a validated consumer can serve several requests.
requestAt : ∀ {Γ T t Δ} → Interface Γ T t → Valid Δ → ∀ xs B → Plan (Import Γ T t Δ xs B)
requestAt i d xs B =
  require (arguments (contextOK i) d xs) inputs λ w →
  require (formationOf d (infer d B)) request λ b →
  let m = assignment (contextOK i) d w
      a = substitute m (Formed.formation (resultType i))
      p = substitute m (resultTerm i)
  in ask (compareTypes d (atLevel _ a) b)
       (λ e → prove (accept i d w b (convert p (Formed.formation b) e))) agrees

plan : ∀ Γ T t Δ xs B → Plan (Import Γ T t Δ xs B)
plan Γ T t Δ xs B =
  require (Rules.replay Γ T t) source λ i →
  require (Rules.validateContext Δ) target λ d → requestAt i d xs B

check : ∀ Γ T t Δ xs B → Decide (Import Γ T t Δ xs B)
check Γ T t Δ xs B = decide (plan Γ T t Δ xs B)

module Example where
  open import Agda.Builtin.Bool using (false)
  open import RecordDecisions using (replay; module Test)
  open Test using (accepts)
  open import CompareDeclarations using (module Cases)
  open Cases using (shorter; original; swapped; wrong)

  -- Producer: r : { X, Y }, chosen : U 0 = r.X, x : chosen.
  Γ = param (local (param nil shorter) (U 0) (Get on 0 (var 0))) (var 0)
  -- Consumer: s : { Y, X }, y : s.X.
  reversed = RCons on 1 (U 0) (RCons on 0 (U 0) (RNil on))
  Δ = param (param nil reversed) (Get on 0 (var 0))
  xs = var 0 ∷ var 1 ∷ []
  X = Get on 0 (var 1)
  Y = Get on 1 (var 1)

  client : ∀ args B → Decide (Import Γ (var 1) (var 0) Δ args B)
  client args B = check Γ (var 1) (var 0) Δ args B

  forwarded : accepts (client xs X) ≡ true
  forwarded = refl
  otherType : accepts (client xs Y) ≡ false
  otherType = refl
  badArgument : accepts (client (var 1 ∷ var 1 ∷ []) X) ≡ false
  badArgument = refl
  missing : accepts (client (var 1 ∷ []) X) ≡ false
  missing = refl
  extra : accepts (client (var 0 ∷ xs) X) ≡ false
  extra = refl
  badRequest : accepts (client xs (var 0)) ≡ false
  badRequest = refl

  -- At the requested type, compare the method's domain and result by key.
  method : ∀ B → Decide (Import (param nil original) original (var 0) (param nil swapped) (var 0 ∷ []) B)
  method B = check (param nil original) original (var 0) (param nil swapped) (var 0 ∷ []) B

  exchanged : accepts (method swapped) ≡ true
  exchanged = refl
  backwards : accepts (method wrong) ≡ false
  backwards = refl

  -- The specialization identifies X and Y. The original claim still fails.
  E = RNil on
  e = Rec on [] E end
  pair = Rec on (0 ∷ 1 ∷ []) shorter (E ▹ E ▹ end)
  args = e ∷ pair ∷ []
  falseType = Get on 1 (var 2)
  σ = images Γ args

  literalArgument : accepts (check Γ (var 1) (var 0) nil args E) ≡ true
  literalArgument = refl
  specialized : accepts (replay nil (sub σ falseType) (sub σ (var 0))) ≡ true
  specialized = refl
  invalidSource : accepts (check Γ falseType (var 0) nil args E) ≡ false
  invalidSource = refl

  -- Two more definitions of chosen in the producer, one alias of s.X
  -- in the caller. The lambda must refer past its own argument.
  chain = local (local Γ (U 0) (var 1)) (U 0) (var 0)
  caller = local Δ (U 0) X
  outerArgs = var 1 ∷ var 2 ∷ []
  f = Lam E (var 1) (var 3)
  F = Pi E (var 1)

  openBody : sub (images chain outerArgs) f ≡ Lam E (Get on 0 (var 3)) (var 2)
  openBody = refl
  aliases : accepts (check chain F f caller outerArgs F) ≡ true
  aliases = refl

  -- An opaque r : E need not convert to the empty record literal e.
  -- A proof at P r need not supply P e.
  family = param (param (param nil E) (Pi E (U 0))) (App (var 0) (var 1))
  originalClaim = App (var 1) (var 2)
  rebuilt = App (var 1) e
  identity = var 0 ∷ var 1 ∷ var 2 ∷ []

  atParameter : accepts (check family originalClaim (var 0) family identity originalClaim) ≡ true
  atParameter = refl
  noEta : accepts (check family originalClaim (var 0) family identity rebuilt) ≡ false
  noEta = refl

  unused = local nil (U 0) (U 0)
  badDefinition : accepts (check unused (U 1) (U 0) nil [] (U 1)) ≡ false
  badDefinition = refl

  badConsumer : accepts (check nil (U 1) (U 0) unused [] (U 1)) ≡ false
  badConsumer = refl

  -- A request can require more work than replaying the producer.
  open import NestedChecking using (limited)
  open import RecordReplay using (Verdict; outcome; pending; accepted)
  delayed = Let (U 0) X (var 0)

  bounded : Nat → Term → Verdict
  bounded k B = outcome (Requests.run (limited k) (plan Γ (var 1) (var 0) Δ xs B))

  immediate : bounded 0 X ≡ accepted
  immediate = refl
  short : bounded 0 delayed ≡ pending
  short = refl
  enough : bounded 1 delayed ≡ accepted
  enough = refl
