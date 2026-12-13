{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

open import Agda.Builtin.Bool using (Bool)
module RawPreservation (records : Bool) where

open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawTerms records
open import RawConversion records
open import RawDefinitions records
open import RawTyping records
open import RawProjection records using (preserves; disjoint)
open import RawExchange records using (Converts; follows; Across; Pairs; node′; _∥_; unchanged; unchanged-fields)
                                renaming (nil to end′)
import RawExchange records as X
open Assigns
open Formed

-- Both relations reach the same positions. Only contractions count as reductions.
data Action : Set where contract rearrange : Action

mutual
  data Move (Γ : Env) : Action → Term → Term → Set where
    fromBody : ∀ {i v} → Body Γ i v → Move Γ contract (var i) v
    betaR : ∀ {A B t a} → Move Γ contract (App (Lam A B t) a) (t [ a ])
    letR : ∀ {A v t} → Move Γ contract (Let A v t) (t [ v ])
    piDomain : ∀ {A C B d} → Move Γ d A C → Move Γ d (Pi A B) (Pi C B)
    piResult : ∀ {A B D d} → Move (assume Γ) d B D → Move Γ d (Pi A B) (Pi A D)
    lamDomain : ∀ {A C B t d} → Move Γ d A C → Move Γ d (Lam A B t) (Lam C B t)
    lamResult : ∀ {A B D t d} → Move (assume Γ) d B D → Move Γ d (Lam A B t) (Lam A D t)
    lamBody : ∀ {A B t u d} → Move (assume Γ) d t u → Move Γ d (Lam A B t) (Lam A B u)
    function : ∀ {f g a d} → Move Γ d f g → Move Γ d (App f a) (App g a)
    operand : ∀ {f a b d} → Move Γ d a b → Move Γ d (App f a) (App f b)
    letType : ∀ {A C v t d} → Move Γ d A C → Move Γ d (Let A v t) (Let C v t)
    letValue : ∀ {A v w t d} → Move Γ d v w → Move Γ d (Let A v t) (Let A w t)
    insideLet : ∀ {A v t u d} → Move (define Γ v) d t u → Move Γ d (Let A v t) (Let A v u)
    projectR : ∀ {e h k ks T xs} (p : Select k ks) →
               Move Γ contract (Get e k (Rec h ks T xs)) (pick p xs)
    swapR : ∀ {e js ks T xs} (s : X.Swap js ks) →
            Move Γ rearrange (Rec e js T xs) (Rec e ks T (X.swap s xs))
    receiverR : ∀ {e k r s d} → Move Γ d r s → Move Γ d (Get e k r) (Get e k s)
    annotationR : ∀ {e ks T U xs d} → Move Γ d T U → Move Γ d (Rec e ks T xs) (Rec e ks U xs)
    entryR : ∀ {e ks T xs ys d} → Change Γ d ks xs ys → Move Γ d (Rec e ks T xs) (Rec e ks T ys)
    columnR : ∀ {e k A B C d} → Move Γ d A C → Move Γ d (RCons e k A B) (RCons e k C B)
    tailR : ∀ {e k A B D d} → Move (assume Γ) d B D → Move Γ d (RCons e k A B) (RCons e k A D)

  data Change (Γ : Env) (d : Action) : (ks : List Nat) → Fields (slots ks) → Fields (slots ks) → Set where
    atEntry : ∀ {k ks x y xs} → Move Γ d x y → Change Γ d (k ∷ ks) (x ▹ xs) (y ▹ xs)
    pastEntry : ∀ {k ks x xs ys} → Change Γ d ks xs ys → Change Γ d (k ∷ ks) (x ▹ xs) (x ▹ ys)

Reduce : Env → Term → Term → Set
Reduce Γ = Move Γ contract

instantiateEq : ∀ {Γ a b} (t : Term) → In Γ a b → In Γ (t [ a ]) (t [ b ])
instantiateEq {Γ} {a} {b} t p = instances (single a) (single b) t same
  where
    same : ∀ i → In Γ (single a i) (single b i)
    same zero = p
    same (suc i) = raw equal

appEq : ∀ {Γ f g a b} → In Γ f g → In Γ a b → In Γ (App f a) (App g b)
appEq {Γ} {f} {g} {a} {b} p q = fromFull (follows
  (mapBoth (λ h → App h (sub (expand Γ) a))
    (λ r → keep (r ▸ stay _ ▸ done)) (λ r → node′ (r ∥ unchanged _ ∥ end′)) (fullExpansion p))
  (mapBoth (App (sub (expand Γ) g))
    (λ r → keep (stay _ ▸ r ▸ done)) (λ r → node′ (unchanged _ ∥ r ∥ end′)) (fullExpansion q)))

getEq : ∀ {Γ e k r s} → In Γ r s → In Γ (Get e k r) (Get e k s)
getEq {e = e} {k} p = fromFull
  (mapBoth (Get e k)
    (λ r → keep (r ▸ done)) (λ r → node′ (r ∥ end′)) (fullExpansion p))

mutual
  asEquation : ∀ {Γ t u d} → Move Γ d t u → In Γ t u
  asEquation (fromBody p) = unfold p
  asEquation betaR = raw (step (beta (stay _) (stay _)))
  asEquation letR = raw (step (zeta (stay _) (stay _)))
  asEquation (piDomain p) = localPi (asEquation p) (raw equal)
  asEquation (piResult p) = localPi (raw equal) (asEquation p)
  asEquation (lamDomain p) = localLam (asEquation p) (raw equal) (raw equal)
  asEquation (lamResult p) = localLam (raw equal) (asEquation p) (raw equal)
  asEquation (lamBody p) = localLam (raw equal) (raw equal) (asEquation p)
  asEquation (function p) = appEq (asEquation p) (raw equal)
  asEquation (operand p) = appEq (raw equal) (asEquation p)
  asEquation (letType p) = trans (asEquation letR) (reverse (asEquation letR))
  asEquation (letValue {t = t} p) = trans (asEquation letR)
    (trans (instantiateEq t (asEquation p)) (reverse (asEquation letR)))
  asEquation (insideLet p) = letBody (asEquation p)
  asEquation (projectR p) = raw (step (projectβ p (stayFields _)))
  asEquation (swapR s) = direct (X.swaps (X.exchange s (unchanged _) (unchanged-fields _)))
  asEquation (receiverR p) = getEq (asEquation p)
  asEquation {Γ = Γ} (annotationR {e} {ks} {xs = xs} p) = fromFull
    (mapBoth (λ X → Rec e ks X (subFields (expand Γ) xs))
      (λ r → keep (r ▸ stayFields _)) (λ r → node′ (r ∥ unchanged-fields _)) (fullExpansion (asEquation p)))
  asEquation {Γ = Γ} (entryR {e} {ks} {T} p) = fromFull
    (entriesEq p (Rec e ks (sub (expand Γ) T)) (λ r → keep (stay _ ▸ r))
                 (λ r → node′ (unchanged _ ∥ r)))
  asEquation {Γ = Γ} (columnR {e} {k} {B = B} p) = fromFull
    (mapBoth (λ X → RCons e k X (sub (expand (assume Γ)) B))
      (λ r → keep (r ▸ stay _ ▸ done)) (λ r → node′ (r ∥ unchanged _ ∥ end′)) (fullExpansion (asEquation p)))
  asEquation {Γ = Γ} (tailR {e} {k} {A} p) = fromFull
    (mapBoth (RCons e k (sub (expand Γ) A))
      (λ r → keep (stay _ ▸ r ▸ done)) (λ r → node′ (unchanged _ ∥ r ∥ end′)) (fullExpansion (asEquation p)))

  entriesEq : ∀ {Γ ks xs ys d} → Change Γ d ks xs ys →
              (wrap : Fields (slots ks) → Term) → (∀ {us vs} → us ⇒ᶠ vs → wrap us ⇒ wrap vs) →
              (∀ {us vs} → Pairs us vs → Across (wrap us) (wrap vs)) →
              Converts (wrap (subFields (expand Γ) xs)) (wrap (subFields (expand Γ) ys))
  entriesEq {Γ = Γ} (atEntry {xs = xs} p) wrap lift pair =
    mapBoth (λ v → wrap (v ▹ subFields (expand Γ) xs))
      (λ q → lift (q ▸ stayFields _)) (λ q → pair (q ∥ unchanged-fields _)) (fullExpansion (asEquation p))
  entriesEq {Γ = Γ} (pastEntry {x = x} p) wrap lift pair =
    entriesEq p (λ xs → wrap (sub (expand Γ) x ▹ xs)) (λ q → lift (stay _ ▸ q)) (λ q → pair (unchanged _ ∥ q))

-- Retype under the same variables when their types or defining equations change.
recontext : ∀ {Γ Δ t T} → (∀ {i A} → Lookup Γ i A → Δ ⊢ var i ∶ A) →
  (∀ {i v} → Body (env Γ) i v → In (env Δ) (var i) v) → Γ ⊢ t ∶ T → Δ ⊢ t ∶ T
recontext {Γ} {Δ} {t} {T} positions bodies proof = restore (substitute mapping proof)
  where
    mapping : Assigns Γ Δ var
    typed mapping {A = A} p rewrite subId var (λ _ → refl) A = positions p
    equations mapping {v = v} p rewrite subId var (λ _ → refl) v = bodies p
    restore : Δ ⊢ sub var t ∶ sub var T → Δ ⊢ t ∶ T
    restore p rewrite subId var (λ _ → refl) t | subId var (λ _ → refl) T = p

changeParam : ∀ {Γ A C t T i} → Γ ⊢ A ∶ U i → In (env Γ) A C →
              param Γ A ⊢ t ∶ T → param Γ C ⊢ t ∶ T
changeParam {Γ} {A} {C} a eq = recontext positions unfold
  where
    positions : ∀ {i B} → Lookup (param Γ A) i B → param Γ C ⊢ var i ∶ B
    positions hereP = convert (variable′ hereP) (renameTyped weakenP a)
      (renameIn suc (λ p → unfold (pastVar p)) (reverse eq))
    positions (skipP p) = variable′ (skipP p)

changeLocal : ∀ {Γ A C v w t T i} → Γ ⊢ A ∶ U i → In (env Γ) A C → In (env Γ) v w →
              local Γ A v ⊢ t ∶ T → local Γ C w ⊢ t ∶ T
changeLocal {Γ} {A} {C} {v} {w} a eq val = recontext positions bodies
  where
    positions : ∀ {i B} → Lookup (local Γ A v) i B → local Γ C w ⊢ var i ∶ B
    positions hereD = convert (variable′ hereD) (renameTyped weakenD a)
      (renameIn suc (λ p → unfold (pastDef p)) (reverse eq))
    positions (skipD p) = variable′ (skipD p)
    bodies : ∀ {i t} → Body (define (env Γ) v) i t → In (define (env Γ) w) (var i) t
    bodies newest = trans (unfold newest)
      (renameIn suc (λ p → unfold (pastDef p)) (reverse val))
    bodies (pastDef p) = unfold (pastDef p)

lookupValue : ∀ {Γ i A v} → Valid Γ → Lookup Γ i A → Body (env Γ) i v → Γ ⊢ v ∶ A
lookupValue (param✓ g a) hereP ()
lookupValue (local✓ g a x) hereD newest = renameTyped weakenD x
lookupValue (param✓ g a) (skipP p) (pastVar q) = renameTyped weakenP (lookupValue g p q)
lookupValue (local✓ g a x) (skipD p) (pastDef q) = renameTyped weakenD (lookupValue g p q)

-- Move a resolved initializer together with its key. Every later type sees
-- exactly the same term when the declaration specializes its tail.
module Swapping (C : Env → Term → Term → Set) where
  private
    module J = Judgments C

  exchangeEntries : ∀ {e Γ js ks xs R} (s : X.Swap js ks) → J.Entries e Γ js xs R →
                    J.Entries e Γ ks (X.swap s xs) R
  exchangeEntries s J.complete = J.complete
  exchangeEntries {e} {Γ} {ks = ks} {xs} s (J.value {k} {A} {B} p x rest) =
    insert (X.move s p) x (exchangeEntries s rest) (X.same s p xs)
    where
      insert : (q : Select k ks) → ∀ {v} → J._⊢_∶_ Γ v A → J.Entries e Γ ks (X.swap s xs) (B [ v ]) →
               pick q (X.swap s xs) ≡ v → J.Entries e Γ ks (X.swap s xs) (RCons e k A B)
      insert q y ys refl = J.value q y ys

open Swapping In public

-- When an initializer changes, its successors see a convertible row.
retarget : ∀ {e h Γ js xs R S ks i} → Entries e Γ js xs R → Row h Γ ks S i →
           In (env Γ) R S → Entries h Γ js xs S
retarget complete emptyRow eq = complete
retarget complete (column _ _ _) eq with disjoint eq
... | ()
retarget (value _ _ _) emptyRow eq with disjoint (reverse eq)
... | ()
retarget (value p x rest) (column _ a b) eq with splitRow eq
... | both refl (both types tails) =
  let y = convert x a types in
  value p y (retarget rest (subRow (argument y) b) (substIn (single _) (supply _) tails))

-- A new receiver specializes each later field by its own projections.
follow : ∀ {Γ e r s ks R S i k A} → Field e r k R A → Row e Γ ks S i →
         (∀ {j B} → Field e s j S B → Γ ⊢ Get e j s ∶ B) →
         In (env Γ) R S → In (env Γ) r s →
         Σ Term (λ B → Both (Field e s k S B) (In (env Γ) A B))
follow head emptyRow eq p q with disjoint (reverse p)
... | ()
follow (next _) emptyRow eq p q with disjoint (reverse p)
... | ()
follow head (column _ _ _) typed p q with splitRow p
... | both refl (both types _) = _ , both head types
follow {e = e} {r} (next {j} f) (column {B = B} _ _ b) typed p q with splitRow p
... | both refl (both _ tails)
  with follow f (subRow (argument (typed head)) b) (λ g → typed (next g))
    (trans (substIn (single (Get e j r)) (supply _) tails) (instantiateEq B (getEq {e = e} {j} q))) q
...   | _ , both g eq = _ , both (next g) eq

changeRow : ∀ {e Γ A C B ks i j} → Γ ⊢ A ∶ U i → In (env Γ) A C →
            Row e (param Γ A) ks B j → Row e (param Γ C) ks B j
changeRow {Γ = Γ} {A} {C} {B} a eq b with subRow mapping b
  where
    mapping : Assigns (param Γ A) (param Γ C) var
    typed mapping {A = T} p rewrite subId var (λ _ → refl) T = changeParam a eq (variable′ p)
    equations mapping {v = v} p rewrite subId var (λ _ → refl) v = unfold p
... | b′ rewrite subId var (λ _ → refl) B = b′

data MaybeStep (Γ : Env) : Term → Term → Set where
  same : ∀ {x} → MaybeStep Γ x x
  changed : ∀ {x y d} → Move Γ d x y → MaybeStep Γ x y

atKey : ∀ {Γ ks xs ys k d} (p : Select k ks) → Change Γ d ks xs ys → MaybeStep Γ (pick p xs) (pick p ys)
atKey (first _ _) (atEntry p) = changed p
atKey (first _ _) (pastEntry _) = same
atKey (skip _ _) (atEntry _) = same
atKey (skip _ k) (pastEntry p) = atKey k p

mutual
  preserve : ∀ {Γ t u T d} → Valid Γ → Γ ⊢ t ∶ T → Move (env Γ) d t u → Γ ⊢ u ∶ T
  preserve g (convert t b eq) p = convert (preserve g t p) b eq
  preserve g (variable′ x) (fromBody p) = lookupValue g x p
  preserve g (product a b) (piDomain p) = product (preserve g a p) (changeParam a (asEquation p) b)
  preserve g (product a b) (piResult p) = product a (preserve (param✓ g a) b p)
  preserve g (lambda a b t) (lamDomain p) = convert
    (lambda (preserve g a p) (changeParam a (asEquation p) b) (changeParam a (asEquation p) t))
    (product a b) (localPi (reverse (asEquation p)) (raw equal))
  preserve g (lambda a b t) (lamResult p) = convert
    (lambda a b′ (convert t b′ (asEquation p))) (product a b)
    (localPi (raw equal) (reverse (asEquation p)))
    where b′ = preserve (param✓ g a) b p
  preserve g (lambda a b t) (lamBody p) = lambda a b (preserve (param✓ g a) t p)
  preserve g (apply′ f x) betaR = betaTyped g (apply′ f x)
  preserve g (apply′ f x) (function p) = apply′ (preserve g f p) x
  preserve g call@(apply′ {B = B} f x) (operand p) = convert (apply′ f (preserve g x p))
    (formation (typeFormed g call)) (instantiateEq B (reverse (asEquation p)))
  preserve g (let′ a x t) letR = substitute (initializer x) t
  preserve g (let′ a x t) (letType p) = let′ a′ (convert x a′ (asEquation p))
    (changeLocal a (asEquation p) (raw equal) t)
    where a′ = preserve g a p
  preserve g l@(let′ {B = B} a x t) (letValue p) = convert
    (let′ a (preserve g x p) (changeLocal a (raw equal) (asEquation p) t))
    (formation (typeFormed g l)) (instantiateEq B (reverse (asEquation p)))
  preserve g (let′ a x t) (insideLet p) = let′ a x (preserve (local✓ g a x) t p)
  preserve g (table′ h) p = table′ (preserveRow g h p)
  preserve g (literal′ h t eq c xs) (annotationR p) =
    convert (literal′ h (preserve g t p) (trans (reverse (asEquation p)) eq) c xs)
            t (reverse (asEquation p))
  preserve g (literal′ h t eq c xs) (entryR p) =
    literal′ h t eq c (preserveEntries g h xs p)
  preserve g (literal′ h t eq c xs) (swapR s) =
    literal′ h t eq (λ a → X.absent s (c a)) (exchangeEntries s xs)
  preserve g (get′ h r f) (projectR k) = preserves (get′ h r f) k
  preserve g (get′ h r f) (receiverR p)
    with follow f h (get′ h (preserve g r p)) (raw equal) (asEquation p)
  ... | _ , both f′ types = convert (get′ h (preserve g r p) f′)
    (formation (fieldFormed h (get′ h r) f)) (reverse types)

  preserveRow : ∀ {e Γ ks R S i d} → Valid Γ → Row e Γ ks R i → Move (env Γ) d R S → Row e Γ ks S i
  preserveRow g (column n a b) (columnR p) =
    column n (preserve g a p) (changeRow a (asEquation p) b)
  preserveRow g (column n a b) (tailR p) = column n a (preserveRow (param✓ g a) b p)

  preserveEntries : ∀ {e h Γ js xs ys ks R i d} → Valid Γ → Row h Γ ks R i → Entries e Γ js xs R →
                    Change (env Γ) d js xs ys → Entries e Γ js ys R
  preserveEntries g emptyRow complete p = complete
  preserveEntries g (column n a b) (value {B = B} k x rest) p
    with update g x (atKey k p)
  ... | both y eq = value k y
    (retarget (preserveEntries g (subRow (argument x) b) rest p)
              (subRow (argument y) b) (instantiateEq B eq))

  update : ∀ {Γ x y A} → Valid Γ → Γ ⊢ x ∶ A → MaybeStep (env Γ) x y →
           Both (Γ ⊢ y ∶ A) (In (env Γ) x y)
  update g x same = both x (raw equal)
  update g x (changed p) = both (preserve g x p) (asEquation p)

-- Every context-free contraction, including one under a binder, is covered.
mutual
  liftOne : ∀ {Γ t u} → One t u → Reduce Γ t u
  liftOne contractApp = betaR
  liftOne contractLet = letR
  liftOne (contractGet p) = projectR p
  liftOne (inside {pi} (here {ts = _ ▹ end} p)) = piDomain (liftOne p)
  liftOne (inside {pi} (later (here {ts = end} p))) = piResult (liftOne p)
  liftOne (inside {lam} (here {ts = _ ▹ _ ▹ end} p)) = lamDomain (liftOne p)
  liftOne (inside {lam} (later (here {ts = _ ▹ end} p))) = lamResult (liftOne p)
  liftOne (inside {lam} (later (later (here {ts = end} p)))) = lamBody (liftOne p)
  liftOne (inside {app} (here {ts = _ ▹ end} p)) = function (liftOne p)
  liftOne (inside {app} (later (here {ts = end} p))) = operand (liftOne p)
  liftOne (inside {def} (here {ts = _ ▹ _ ▹ end} p)) = letType (liftOne p)
  liftOne (inside {def} (later (here {ts = _ ▹ end} p))) = letValue (liftOne p)
  liftOne (inside {def} (later (later (here {ts = end} p)))) = insideLet (liftOne p)
  liftOne (inside {project _ _} (here {ts = end} p)) = receiverR (liftOne p)
  liftOne (inside {rowField _ _} (here {ts = _ ▹ end} p)) = columnR (liftOne p)
  liftOne (inside {rowField _ _} (later (here {ts = end} p))) = tailR (liftOne p)
  liftOne (inside {literal _ ks} (here p)) = annotationR (liftOne p)
  liftOne (inside {literal _ ks} (later p)) = entryR (liftEntry ks p)

  liftEntry : ∀ {Γ} ks {xs ys : Fields (slots ks)} → OneField xs ys → Change Γ contract ks xs ys
  liftEntry [] ()
  liftEntry (_ ∷ ks) (here p) = atEntry (liftOne p)
  liftEntry (_ ∷ ks) (later p) = pastEntry (liftEntry ks p)

preserveSeq : ∀ {Γ t u T} → Valid Γ → Γ ⊢ t ∶ T → Seq t u → Γ ⊢ u ∶ T
preserveSeq g t stop = t
preserveSeq g t (p then ps) = preserveSeq g (preserve g t (liftOne p)) ps

preserveSteps : ∀ {Γ t u T} → Valid Γ → Γ ⊢ t ∶ T → Steps t u → Γ ⊢ u ∶ T
preserveSteps g t ps = preserveSeq g t (ordinarySteps ps)
