{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module HeadExpansion where

open import Agda.Builtin.Bool using (true)
open import RawTerms true
open import RawConversion true
open import WellFounded using (intro)
open import RecordAccessibility

-- Follow only the operator of a call or the receiver of a projection.
data Head : Term → Term → Set where
  call : ∀ {A B t a} → Head (App (Lam A B t) a) (t [ a ])
  bind : ∀ {A v t} → Head (Let A v t) (t [ v ])
  read : ∀ {k ks R xs} (p : Select k ks) → Head (Get on k (Rec on ks R xs)) (pick p xs)
  operator : ∀ {f g a} → Head f g → Head (App f a) (App g a)
  receiver : ∀ {k r s} → Head r s → Head (Get on k r) (Get on k s)

ordinary : ∀ {t u} → Head t u → One t u
ordinary call = contractApp
ordinary bind = contractLet
ordinary (read p) = contractGet p
ordinary (operator h) = inside (here (ordinary h))
ordinary (receiver h) = inside (here (ordinary h))

uniqueHead : ∀ {t u v} → Head t u → Head t v → u ≡ v
uniqueHead call call = refl
uniqueHead bind bind = refl
uniqueHead (read {xs = xs} p) (read q) = agrees p q xs
uniqueHead (operator {a = a} p) (operator q) = cong (λ f → App f a) (uniqueHead p q)
uniqueHead (receiver {k} p) (receiver q) = cong (Get on k) (uniqueHead p q)

-- A different first step either performs the chosen contraction or
-- leaves a head step whose result is reachable from the chosen result.
data Residual (u : Term) : Term → Set where
  hit : Residual u u
  remains : ∀ {x y} → Head x y → u ⇒ y → Residual u x

compete : ∀ {t u x} → Head t u → One t x → Residual u x
compete call contractApp = hit
compete call (inside (here (inside (here _)))) = remains call (stay _)
compete call (inside (here (inside (later (here _))))) = remains call (stay _)
compete call (inside (here (inside (later (later (here p)))))) = remains call (singleStep (parallel p) (stay _))
compete (call {t = t}) (inside (later (here p))) = remains call (singleStep (stay t) (parallel p))
compete bind contractLet = hit
compete bind (inside (here _)) = remains bind (stay _)
compete (bind {t = t}) (inside (later (here p))) = remains bind (singleStep (stay t) (parallel p))
compete bind (inside (later (later (here p)))) = remains bind (singleStep (parallel p) (stay _))
compete (read p) (contractGet {xs = xs} q) rewrite agrees p q xs = hit
compete (read p) (inside (here (inside (here _)))) = remains (read p) (stay _)
compete (read p) (inside (here (inside (later q)))) = remains (read p) (pickStep p (parallelField q))
compete (operator h) (inside (here p)) with compete h p
... | hit = hit
... | remains a q = remains (operator a) (keep (q ▸ stay _ ▸ done))
compete (operator h) (inside (later (here p))) = remains (operator h) (keep (stay _ ▸ parallel p ▸ done))
compete (receiver h) (inside (here p)) with compete h p
... | hit = hit
... | remains a q = remains (receiver a) (keep (q ▸ done))

expand : ∀ {f xs u} → Head (node f xs) u → Children xs → SN u → SN (node f xs)
expand h (intro _ q) n = intro _ (descend h q n)
  where
    descend : ∀ {f xs u} → Head (node f xs) u → (∀ ys → OneField xs ys → Children ys) →
              SN u → ∀ x → One (node f xs) x → SN x
    descend h q n _ (inside p) with compete h (inside p)
    ... | hit = n
    ... | remains a step′ = expand a (q _ p) (after n (sequential step′))
    descend call _ n _ contractApp = n
    descend bind _ n _ contractLet = n
    descend (read p) _ n _ (contractGet {xs = xs} r) rewrite agrees r p xs = n

-- A fresh variable stays at the head through applications and projections.
data Rigid : Term → Set where
  fresh : ∀ {i} → Rigid (var i)
  apply : ∀ {f a} → Rigid f → Rigid (App f a)
  projectFrom : ∀ {k r} → Rigid r → Rigid (Get on k r)

keepsHead : ∀ {t u} → Rigid t → One t u → Rigid u
keepsHead (apply h) (inside (here p)) = apply (keepsHead h p)
keepsHead (apply h) (inside (later (here _))) = apply h
keepsHead (projectFrom h) (inside (here p)) = projectFrom (keepsHead h p)

rigid : ∀ {f xs} → Rigid (node f xs) → Children xs → SN (node f xs)
rigid h (intro _ q) = intro _ (descend h q)
  where
    descend : ∀ {f xs} → Rigid (node f xs) → (∀ ys → OneField xs ys → Children ys) →
              ∀ x → One (node f xs) x → SN x
    descend h q _ (inside p) = rigid (keepsHead h (inside p)) (q _ p)
    descend (apply ()) _ _ contractApp
    descend (projectFrom ()) _ _ (contractGet _)

-- A missing side condition would let a discarded initializer loop.
module Test where
  open import RecordConversion using (run; exhausted)
  open import NestedReplay using (replay)
  open import RecordReplay using (accepted; rejected)
  open import RecordBudget using (Ready)
  open import RawTyping true using (nil)

  loopBody = App (var 0) (var 0)
  self = Lam (U 0) (U 0) loopBody
  loop = App self self
  discard = Let (U 0) loop (U 0)
  short : Head discard (U 0)
  short = bind
  diverges : SN discard → Empty
  diverges (intro _ h) = diverges (h _ (inside (later (here contractApp))))

  never : ∀ b → run b discard ≡ exhausted
  never zero = refl
  never (suc b) rewrite never b = refl

  -- Contracting the inner let first discards y y. Contracting the
  -- outer one first puts the loop in that same initializer.
  twoLets = Let (U 0) self (Let (U 0) loopBody (U 0))
  finishes : Ready (run 2 twoLets)
  finishes ()
  notAll : SN twoLets → Empty
  notAll (intro _ h) = diverges (h _ contractLet)
  illTyped : replay 1 nil (U 1) twoLets ≡ rejected
  illTyped = refl

  left = Let (U 1) (U 0) (var 0)
  R = RCons on 1 (U 1) (RCons on 2 (U 1) (RNil on))
  pair = Rec on (2 ∷ 1 ∷ []) R (left ▹ U 0 ▹ end)
  typed : replay 0 nil (U 1) (Get on 1 pair) ≡ accepted
  typed = refl

  key : Select 1 (2 ∷ 1 ∷ [])
  key = skip (λ ()) (first refl none)
  head : Head (Get on 1 pair) (U 0)
  head = read key
  sortSN : ∀ {i} → SN (U i)
  sortSN = passive sort noneLeft
  fields : SN R
  fields = passive column (sortSN and passive column (sortSN and passive empty noneLeft and noneLeft) and noneLeft)
  ignored : SN left
  ignored = expand bind (sortSN and sortSN and intro _ (λ _ ()) and noneLeft) sortSN
  terminates : SN (Get on 1 pair)
  terminates = expand head (passive entries (fields and ignored and sortSN and noneLeft) and noneLeft) sortSN
