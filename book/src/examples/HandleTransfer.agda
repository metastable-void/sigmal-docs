{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module HandleTransfer where

open import FunctionTerms
open import FunctionConversion using (U)
open import LocalDefinitions using (pastVar; newest)
open import FunctionTyping
open import FunctionChecking using (yes; no; incomplete; module Check)
open import FunctionNormalization using (module WithBudget; natEq; outcome; accepted)
-- Oldest first: Tag : U 0, H : U 0, tag : H → Tag, pass : H → H, h : H.
context : Context
context = param withPass (var 2)
  where
    types = param (param nil (U 0)) (U 0)
    withTag = param types (Pi (var 0) (var 2))
    withPass = param withTag (Pi (var 1) (var 2))

data Role : Set where
  handle copyable transferFn borrowFn saveFn savedClosure other : Role
  packet moveField copyField sharedHandle lendFn : Role

roleAt : List Role → Nat → Role
roleAt [] i = other
roleAt (r ∷ rs) zero = r
roleAt (r ∷ rs) (suc i) = roleAt rs i

data Usage : Set where
  transferred captured retained unavailable unsupported : Usage
  -- Index of the binding that supplies the returned view's grant.
  lent : Nat → Usage

-- A pending application can hold the grant while its argument is checked.
data Holder : Set where
  atBinding : Nat → Holder
  inCallable : Holder

underBinder : Holder → Holder
underBinder (atBinding i) = atBinding (suc i)
underBinder inCallable = inCallable

useHandle : Usage → Holder → Nat → Usage
useHandle _ inCallable _ = unavailable
useHandle success (atBinding owner) i with natEq i owner
... | yes _ = success
... | no _ = unavailable

-- A shared view blocks the move for its explicit scope. The fixture tracks
-- one movable grant, so even an unrelated ambient view can block a move.
moveFrom : List Role → Usage → Holder → Nat → Usage
moveFrom [] success owner i = useHandle success owner i
moveFrom (sharedHandle ∷ _) _ _ _ = unavailable
moveFrom (_ ∷ rest) success owner i = moveFrom rest success owner i

-- tag ends its borrow on return. A lender here preserves the supplied grant.
readFrom : (Nat → Usage) → List Role → Holder → Term → Usage
readFrom result roles owner (var i) with roleAt roles i
... | handle = useHandle (result i) owner i
... | sharedHandle = result i
... | _ = unsupported
readFrom _ _ _ (node _ _) = unsupported

takeOwner : Usage → Usage
takeOwner transferred = transferred
takeOwner (lent _) = unavailable
takeOwner unavailable = unavailable
takeOwner _ = unsupported

-- A packet parameter has one independently owned field and a copyable field
-- with no loan. Its accessors accept a direct reference to that parameter.
atPacket : List Role → Term → (Nat → Usage) → Usage
atPacket roles (var i) access with roleAt roles i
... | packet = access i
... | _ = unsupported
atPacket _ (node _ _) _ = unsupported

-- If the initializer moved the grant, it must leave this scope in the result.
-- Exercising cleanup of an owner left behind requires a larger fragment.
leaveOwner : Usage → Usage
leaveOwner retained = unsupported
leaveOwner (lent _) = unavailable
leaveOwner result = result

-- A saved handle is still the same grant, now held by a closure. In this
-- fragment the closure accepts an independently available copyable token.
enclose : Usage → Usage
enclose transferred = captured
enclose (lent _) = unavailable
enclose unavailable = unavailable
enclose _ = unsupported

-- The caller can supply a copyable tag after the callable captures the handle.
invoke : Usage → Usage → Usage
invoke captured retained = transferred
invoke captured unavailable = unavailable
invoke unavailable _ = unavailable
invoke _ _ = unsupported

-- A reference to the local view inherits its initializer's source.
-- An outer source crosses the binder by dropping one de Bruijn index.
leaveLocal : Usage → Usage → Usage
leaveLocal source (lent zero) = source
leaveLocal _ (lent (suc i)) = lent i
leaveLocal _ result = result

usage : ∀ {Γ t T} → List Role → Holder → Γ ⊢ t ∶ T → Usage
usage roles owner (variable′ {i = i} _) with roleAt roles i
... | handle = moveFrom roles transferred owner i
... | packet = useHandle unsupported owner i
... | savedClosure = moveFrom roles captured owner i
... | copyable = retained
... | sharedHandle = lent i
... | _ = unsupported
usage roles owner (apply′ {f = var i} {a = a} f x) with roleAt roles i
... | transferFn = takeOwner (usage roles owner x)
... | saveFn = enclose (usage roles owner x)
... | savedClosure = invoke (moveFrom roles captured owner i) (usage roles inCallable x)
... | borrowFn = readFrom (λ _ → retained) roles owner a
... | lendFn = readFrom lent roles owner a
... | moveField = atPacket roles a (moveFrom roles transferred owner)
... | copyField = atPacket roles a (λ _ → retained)
... | _ = unsupported
usage roles owner (apply′ {f = node _ _} f x) = invoke (usage roles owner f) (usage roles inCallable x)
usage roles owner (let′ a x t) with usage roles owner x
... | transferred = leaveOwner (usage (handle ∷ roles) (atBinding 0) t)
... | captured = leaveOwner (usage (savedClosure ∷ roles) (atBinding 0) t)
... | source@(lent _) = leaveLocal source (usage (sharedHandle ∷ roles) (underBinder owner) t)
... | retained = leaveLocal unavailable (usage (copyable ∷ roles) (underBinder owner) t)
... | unavailable = unavailable
... | unsupported = unsupported
usage roles owner (convert t _ _) = usage roles owner t
usage roles owner (universe′ _) = unsupported
usage roles owner (product _ _) = unsupported
usage roles owner (lambda {t = var (suc i)} _ _ _) with roleAt roles i
... | handle = moveFrom roles captured owner i
... | _ = unsupported
usage roles owner (lambda _ _ _) = unsupported

data Result : Set where
  checked : Usage → Result
  illTyped outOfSteps : Result

checkWithBudget : Nat → Context → List Role → Nat → Term → Term → Result
checkWithBudget k Γ roles owner T t with WithBudget.replay k Γ T t
... | yes interface = checked (usage roles (atBinding owner) (Check.Interface.resultTerm interface))
... | no _ = illTyped
... | incomplete _ = outOfSteps

checkAt : Context → List Role → Nat → Term → Term → Result
checkAt = checkWithBudget 2

check : Term → Result
check = checkAt context (handle ∷ transferFn ∷ borrowFn ∷ other ∷ other ∷ []) 0 (var 3)

once twice forwarded : Term
once = App (var 1) (var 0)
twice = Let (var 3) once (App (var 2) (var 1))
forwarded = Let (var 3) once (App (var 2) (var 0))

onceOK : check once ≡ checked transferred
onceOK = refl

twiceFails : check twice ≡ checked unavailable
twiceFails = refl

forwardedOK : check forwarded ≡ checked transferred
forwardedOK = refl

wrongArgument : check (App (var 1) (var 1)) ≡ illTyped
wrongArgument = refl

typeAliasOutsideFragment : check (Let (U 0) (var 3) (var 1)) ≡ checked unsupported
typeAliasOutsideFragment = refl

sameAfterReduction : Reduce (env context) twice once
sameAfterReduction = letR

-- tag h; pass h
borrowThenMove : check (Let (var 4) (App (var 2) (var 0)) (App (var 2) (var 1))) ≡ checked transferred
borrowThenMove = refl

-- After binding moved = pass h, try to borrow either h or moved, then return moved.
readAfterMove : Nat → Term
readAfterMove i = Let (var 3) once (Let (var 5) (App (var 3) (var i)) (var 1))

borrowOld : check (readAfterMove 1) ≡ checked unavailable
borrowOld = refl

borrowOwner : check (readAfterMove 0) ≡ checked transferred
borrowOwner = refl

functionBody : ∀ {Γ t T} → Role → List Role → Γ ⊢ t ∶ T → Usage
functionBody {t = Lam _ _ _} formal imports p = usage (formal ∷ imports) (atBinding 0) (LambdaParts.term (lambdaParts p))
functionBody _ _ _ = unsupported

module Partial where
  -- An imported producer with type H -> Tag -> H. Its first parameter
  -- receives the single grant; the client supplies a copyable tag later.
  types = param (param nil (U 0)) (U 0)
  signature : Term → Term → Term
  signature h tag = Pi h (Pi (ren suc tag) (ren suc (ren suc h)))

  -- The caller transfers its handle to the producer's first parameter.
  -- The grant promised in the result must come from this binding.
  checkProducer : Context → List Role → Term → Term → Term → Result
  checkProducer Γ roles h tag t with WithBudget.replay 2 Γ (signature h tag) t
  ... | no _ = illTyped
  ... | incomplete _ = outOfSteps
  ... | yes ok = checked (functionBody handle roles (Check.Interface.resultTerm ok))

  permit : Result → Role
  permit (checked captured) = saveFn
  permit _ = other

  resultType = Pi (var 2) (var 2)
  producer = Lam (var 0) resultType (Lam (var 2) (var 2) (var 1))
  contract = permit (checkProducer types [] (var 0) (var 1) producer)

  checked-producer : contract ≡ saveFn
  checked-producer = refl

  -- With an ambient handle, returning it instead has the same core type.
  -- The advertised transfer would have to return the caller's handle.
  withAmbient = param types (var 0)
  ambientResult = Pi (var 3) (var 3)
  useAmbient = Lam (var 3) (var 3) (var 2)
  same-core-type : outcome (WithBudget.replay 2 withAmbient (Pi (var 1) ambientResult)
                                  (Lam (var 1) ambientResult useAmbient)) ≡ accepted
  same-core-type = refl

  wrong-grant : checkProducer withAmbient (handle ∷ []) (var 1) (var 2)
    (Lam (var 1) ambientResult useAmbient) ≡ checked unavailable
  wrong-grant = refl

  -- The client knows the checked contract and type. The producer's body
  -- is absent from its context. Nearest entries: token, saved, h, pass, tag.
  withSaved = param context (signature (var 3) (var 4))
  client = param withSaved (var 5)
  roles = copyable ∷ contract ∷ handle ∷ transferFn ∷ borrowFn ∷ []
  clientCheck = checkAt client roles 2
  laterType = Pi (var 6) (var 6)
  partial = App (var 1) (var 2)
  withLater = Let laterType partial
  call = App (var 0) (var 1)

  still-owned : clientCheck laterType partial ≡ checked captured
  still-owned = refl

  direct : clientCheck (var 5) (App partial (var 0)) ≡ checked transferred
  direct = refl

  named : clientCheck (var 5) (withLater call) ≡ checked transferred
  named = refl

  forwarded-closure : clientCheck (var 5)
    (withLater (Let (ren suc laterType) (var 0) (App (var 0) (var 2)))) ≡ checked transferred
  forwarded-closure = refl

  -- wait = saved h; t = tag h; wait t. The first application has returned.
  borrow-old : clientCheck (var 5)
    (withLater (Let (var 7) (App (var 5) (var 3)) (App (var 1) (var 0)))) ≡ checked unavailable
  borrow-old = refl

  -- wait = saved h; h′ = wait token; wait token.
  call-twice : clientCheck (var 5)
    (withLater (Let (var 6) call (App (var 1) (var 2)))) ≡ checked unavailable
  call-twice = refl

  old-closure : clientCheck (var 5)
    (withLater (Let (ren suc laterType) (var 0) (App (var 1) (var 2)))) ≡ checked unavailable
  old-closure = refl

  -- (saved h) (tag h). The callable holds the grant before tag sees h.
  readTag = App (var 4) (var 2)
  competingArgument = App partial readTag
  operator-first : clientCheck (var 5) competingArgument ≡ checked unavailable
  operator-first = refl

  -- Moving the existing closure into function position has the same ordering.
  named-operator-first : clientCheck (var 5)
    (withLater (App (var 0) (ren suc readTag))) ≡ checked unavailable
  named-operator-first = refl

  -- Looking up pass holds no grant. The argument may read and then move h.
  readThenReturn = Let (var 6) readTag (var 3)
  read-in-argument : clientCheck (var 5)
    (App (var 3) readThenReturn) ≡ checked transferred
  read-in-argument = refl

  -- An independent copy of the tag may be obtained before the transfer.
  borrow-first : clientCheck (var 5)
    (Let (var 6) readTag (App (ren suc partial) (var 0))) ≡ checked transferred
  borrow-first = refl

-- Recheck the same core identity and forwarding wrapper under two possible
-- interfaces. Each published role describes the formal and the result.
module Reexport where
  data Contract : Set where
    owned shared : Contract

  formal : Contract → Role
  formal owned = handle
  formal shared = sharedHandle

  checkFunction : Contract → Context → List Role → Term → Term → Result
  checkFunction c Γ imports h fn with WithBudget.replay 2 Γ (Pi h (ren suc h)) fn
  ... | yes ok = checked (functionBody (formal c) imports (Check.Interface.resultTerm ok))
  ... | no _ = illTyped
  ... | incomplete _ = outOfSteps

  publish : Contract → Result → Role
  publish owned (checked transferred) = transferFn
  publish shared (checked (lent 0)) = lendFn
  publish _ _ = other

  types = Partial.types
  identity = Lam (var 0) (var 1) (var 0)
  access : Contract → Role
  access c = publish c (checkFunction c types [] (var 0) identity)

  -- Dependency, H, Tag. Inside the lambda slot zero is its own formal.
  imports = param types (Pi (var 0) (var 1))
  wrapper = Lam (var 1) (var 2) (App (var 1) (var 0))
  forward : Contract → Contract → Role
  forward advertised dependency = publish advertised
    (checkFunction advertised imports (access dependency ∷ []) (var 1) wrapper)

  -- With the identity available for unfolding, the wrapper reduces to it.
  transparent = local types (Pi (var 0) (var 1)) identity
  unfolded = Lam (var 1) (var 2) (App (ren suc (ren suc identity)) (var 0))
  unfoldCall : Reduce (env transparent) wrapper unfolded
  unfoldCall = lamBody (function (fromBody (pastVar newest)))
  reduceCall : Reduce (env transparent) unfolded (ren suc identity)
  reduceCall = lamBody betaR

  moves : forward owned owned ≡ transferFn
  moves = refl
  lends : forward shared shared ≡ lendFn
  lends = refl
  changedToLoan : forward owned shared ≡ other
  changedToLoan = refl
  changedToMove : forward shared owned ≡ other
  changedToMove = refl

  -- Nearest entries: re-exported function, h, pass, tag, H, Tag.
  Γ = param context (Pi (var 3) (var 4))
  clientWith : Role → Term → Term → Result
  clientWith role = checkAt Γ (role ∷ handle ∷ transferFn ∷ borrowFn ∷ []) 1

  client : Contract → Term → Term → Result
  client c = clientWith (forward c c)
  accessH = App (var 0) (var 1)
  passResult = App (var 2) accessH
  -- v = access h; seen = tag h; tag v
  inspect = Let (var 4) accessH (Let (var 6) (App (var 4) (var 2)) (App (var 5) (var 1)))
  afterInspection = Let (var 5) inspect (App (var 3) (var 2))

  ownedResult : client owned (var 4) passResult ≡ checked transferred
  ownedResult = refl
  viewIsNotOwner : client shared (var 4) passResult ≡ checked unavailable
  viewIsNotOwner = refl
  loanEnds : client shared (var 4) afterInspection ≡ checked transferred
  loanEnds = refl
  oldOwnerGone : client owned (var 4) afterInspection ≡ checked unavailable
  oldOwnerGone = refl

  -- v = access h; u = pass h; tag v. The shared view is used after the move.
  useAfterPass = Let (var 4) accessH (Let (var 5) (App (var 3) (var 2)) (App (var 5) (var 1)))
  moveDuringLoan : client shared (var 5) useAfterPass ≡ checked unavailable
  moveDuringLoan = refl
  movedTwice : client owned (var 5) useAfterPass ≡ checked unavailable
  movedTwice = refl

  -- v = forward h; r = forward v. Both views depend on h.
  withViews : Term → Term
  withViews t = Let (var 4) accessH (Let (var 5) (App (var 1) (var 0)) t)

  duringBoth = withViews (Let (var 6) (App (var 4) (var 3)) (App (var 6) (var 1)))
  afterBoth = Let (var 5) (withViews (App (var 5) (var 0))) (App (var 3) (var 2))

  moveDuringBoth : client shared (var 5) duringBoth ≡ checked unavailable
  moveDuringBoth = refl

  moveAfterBoth : client shared (var 4) afterBoth ≡ checked transferred
  moveAfterBoth = refl

  -- Returning r through v still names h at index 1 in the client.
  throughBoth : client shared (var 4) (withViews (var 0)) ≡ checked (lent 1)
  throughBoth = refl
  outerSource : client shared (var 4) (withViews (App (var 2) (var 3))) ≡ checked (lent 1)
  outerSource = refl
  afterTag : client shared (var 4)
    (Let (var 5) (App (var 3) (var 1)) (App (var 1) (var 2))) ≡ checked (lent 1)
  afterTag = refl

  -- A second view has the right type but comes from outside the function.
  ambient = param types (var 0)
  otherView = Lam (var 1) (var 2) (var 1)
  unrelated = checkFunction shared ambient (sharedHandle ∷ []) (var 1) otherView
  otherSource : unrelated ≡ checked (lent 1)
  otherSource = refl
  wrongSource : publish shared unrelated ≡ other
  wrongSource = refl

  -- Saving the outside view cannot hide its source or taint a return of h.
  viaLocal : Nat → Role
  viaLocal i = publish shared (checkFunction shared ambient (sharedHandle ∷ []) (var 1)
    (Lam (var 1) (var 2) (Let (var 2) (var 1) (var i))))
  savedAmbient : viaLocal 0 ≡ other
  savedAmbient = refl
  ownFormal : viaLocal 1 ≡ lendFn
  ownFormal = refl

  -- local = pass h; access local. Only an owned result can leave this scope.
  takeLocal = Let (var 4) (App (var 2) (var 1)) (App (var 1) (var 0))
  leaveWithOwner : client owned (var 4) takeLocal ≡ checked transferred
  leaveWithOwner = refl
  loanCannotEscape : client shared (var 4) takeLocal ≡ checked unavailable
  loanCannotEscape = refl

-- Compare the sequences of handle transfers on the two vector paths.
-- The ordinary coverage proof excludes the second sequence at length zero.
module IndexedJoin where
  open import DependentReductions as D using (Vec; cons)
  open import NaturalCoverage as C using (Unit; unit; Empty; fromEmpty)

  path : ∀ {n} → Vec Unit n → Result
  path D.nil = check once
  path (cons _ _ _) = check twice

  -- The length equality comes from the checked motive of the vector match.
  atZero : ∀ {n} (xs : Vec Unit n) → n D.≡ 0 → path xs ≡ checked transferred
  atZero D.nil _ = onceOK
  atZero (cons k _ _) e =
    fromEmpty (C.replay {x = C.s (C.hole 0)} {y = C.z} C.succZero (λ _ → k) e)

  empty-input : ∀ (xs : Vec Unit 0) → path xs ≡ checked transferred
  empty-input xs = atZero xs D.refl

  nonempty-input : ∀ k u (xs : Vec Unit k) → path (cons k u xs) ≡ checked unavailable
  nonempty-input k u xs = twiceFails

  no-uniform-transfer : (∀ n (xs : Vec Unit n) → path xs ≡ checked transferred) → Empty
  no-uniform-transfer all with all 1 (cons 0 unit D.nil)
  ... | ()
