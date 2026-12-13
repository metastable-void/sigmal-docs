{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module SiteRenaming where

open import Agda.Builtin.Nat using (_+_)
open import Agda.Builtin.Sigma using (_,_; fst; snd)
open import FunctionTerms
open import FunctionTyping using (Lookup; hereP; skipP; Renames; env; _⊢_∶_; renameTyped)
open Renames
open import LocalDefinitions using (Body; pastVar; In; renameIn; unfold)
open import FunctionChecking using (Decide; yes; no)
open import RecordKeyReplay using (Member; here; later; onLeft; onRight)
open import SequenceLiterals using (module Lists)
open Lists using (_++_)
import FieldKeyContext as F
open F.Table
open import FunctionNormalization using (absurd)
open import FamilyBranches using (identity; one; idR; id-ren)
open import JointLevelComparison using (choose)
open import OptionWire using (Fin; first; next)
open import IntegerConversions using (magnitude)
open import SiteParameters using (Injective; rename)
open import ClosedSymbols using (Key; local; natural; text; bytes)
open import KeyPayloadTyping using (sequence; points; module Literals)
open Literals using (textTrees; byteTrees)
open import FiniteSums using (octet)
open import KeyPayloads using (instanceAt)
open import ResolvedKeyConversion using (ctx; count; up; sameIndex; module Read)

-- Site variables occupy the first m positions. Shift the entire older context as a block.
route : ∀ {m} → Nat → (Fin m → Nat) → Ren
route {zero} n f i = n + i
route {suc m} n f zero = f first
route {suc m} n f (suc i) = route n (λ j → f (next j)) i

atSite : ∀ {m} n (f : Fin m → Nat) i → route n f (magnitude i) ≡ f i
atSite n f first = refl
atSite n f (next i) = atSite n (λ j → f (next j)) i

older : ∀ {m} n (f : Fin m → Nat) i → route n f (m + i) ≡ n + i
older {zero} n f i = refl
older {suc m} n f i = older n (λ j → f (next j)) i

offset : ∀ n → Renames (ctx 0) (ctx n) (λ i → n + i)
offset zero = identity
offset (suc n) = one (offset n)

-- Site variables contribute no equations to raw conversion.
bodies : ∀ {m} n (f : Fin m → Nat) {i v} → Body (env (ctx m)) i v →
         Body (env (ctx n)) (route n f i) (ren (route n f) v)
bodies {zero} n f p = body (offset n) p
bodies {suc m} n f (pastVar {v = v} p)
  rewrite renRen (route n f) suc (route n (λ j → f (next j))) (λ _ → refl) v =
  bodies n (λ j → f (next j)) p

carrier : ∀ {m} n (f : Fin m → Nat) → route n f m ≡ n
carrier {zero} zero f = refl
carrier {zero} (suc n) f = cong suc (carrier {zero} n f)
carrier {suc m} n f = carrier n (λ j → f (next j))

lookup : ∀ {n} (i : Fin n) → Lookup (ctx n) (magnitude i) (var n)
lookup first = hereP
lookup (next i) = skipP (lookup i)

move : ∀ {m n} → (Fin m → Fin n) → Ren
move {m} {n} f = route n (λ i → magnitude (f i))

typed : ∀ {m n} (f : Fin m → Fin n) → Renames (ctx m) (ctx n) (move f)
position (typed {zero} {n} f) p = position (offset n) p
position (typed {suc m} {n} f) hereP rewrite carrier n (λ i → magnitude (f i)) = lookup (f first)
position (typed {suc m} {n} f) (skipP {B = B} p)
  rewrite renRen (move f) suc (move (λ j → f (next j))) (λ _ → refl) B =
  position (typed (λ j → f (next j))) p
body (typed {m} {n} f) p = bodies n (λ i → magnitude (f i)) p

forward : ∀ {m n} (f : Fin m → Fin n) {t u} →
          In (env (ctx m)) t u → In (env (ctx n)) (ren (move f) t) (ren (move f) u)
forward f = renameIn (move f) (λ p → unfold (body (typed f) p))

split : ∀ k (P : Nat → Set) → ((i : Fin k) → P (magnitude i)) → (∀ j → P (k + j)) → ∀ x → P x
split zero P site base x = base x
split (suc k) P site base zero = site first
split (suc k) P site base (suc x) = split k (λ j → P (suc j)) (λ i → site (next i)) base x

-- For the reverse direction only raw conversion is needed. An extra target
-- site need not have a well-typed value in the smaller context.
module Back {m n : Nat} (f : Fin m → Fin n) (inj : Injective f) where
  find : Fin n → Nat
  find j with choose m (λ i → f i ≡ j) (λ i → sameIndex (f i) j)
  ... | yes (i , _) = magnitude i
  ... | no _ = m

  found : ∀ i → find (f i) ≡ magnitude i
  found i with choose m (λ j → f j ≡ f i) (λ j → sameIndex (f j) (f i))
  ... | yes (j , eq) = cong magnitude (inj eq)
  ... | no miss = absurd (miss (i , refl))

  undo = route m find

  restored : ∀ i → undo (move f i) ≡ i
  restored = split m (λ i → undo (move f i) ≡ i)
    (λ i → cong undo (atSite n (λ j → magnitude (f j)) i) ∙ (atSite m find (f i) ∙ found i))
    (λ j → cong undo (older n (λ i → magnitude (f i)) j) ∙ older m find j)

  reflect : ∀ t u → In (env (ctx n)) (ren (move f) t) (ren (move f) u) → In (env (ctx m)) t u
  reflect t u e with renameIn undo (λ p → unfold (bodies m find p)) e
  ... | h rewrite renRen undo (move f) idR restored t | renRen undo (move f) idR restored u
                | id-ren t | id-ren u = h

shift : ∀ n t → ren (λ i → n + i) t ≡ up n t
shift zero t = id-ren t
shift (suc n) t = sym (renRen suc (λ i → n + i) (λ i → suc (n + i)) (λ _ → refl) t) ∙
                  cong (ren suc) (shift n t)

prefix : ∀ {m} n (g : Fin m → Nat) t → ren (route n g) (up m t) ≡ up n t
prefix {zero} n g t = shift n t
prefix {suc m} n g t =
  renRen (route n g) suc (route n (λ i → g (next i))) (λ _ → refl) (up m t) ∙
  prefix n (λ i → g (next i)) t

module Keys {m n : Nat} (f : Fin m → Fin n) where
  dest = rename f
  g = λ i → magnitude (f i)

  tags : ∀ k → Read.tag m k ≡ Read.tag n (dest k)
  tags (text _) = refl
  tags (bytes _) = refl
  tags (natural _) = refl
  tags (local _) = refl

  payload : ∀ k → ren (move f) (Read.payload m k) ≡ Read.payload n (dest k)
  payload (text xs) = prefix n g (sequence points (textTrees xs))
  payload (bytes xs) = prefix n g (sequence octet (byteTrees xs))
  payload (natural x) = prefix n g (count x)
  payload (local i) = cong var (atSite n g i)

  generated : ∀ k → ren (move f) (Read.term m k) ≡ Read.term n (dest k)
  generated k = cong₂ (λ a b → App a b)
    (prefix n g (instanceAt (Read.tag m k)) ∙ cong (λ i → up n (instanceAt i)) (tags k))
    (payload k)

-- Match every site in one comparison to the same verified origin in another.
module Include {S : Set} (same : (x y : S) → Decide (x ≡ y)) (xs ys : List (Key S))
               (keep : ∀ {s} → Member (local s) xs → Member (local s) ys) where
  module A = F.Fields same xs
  module B = F.Fields same ys

  image : Fin A.n → Fin B.n
  image i = fst (index B.t (keep (used A.t i)))

  agrees : ∀ i → origin B.t (image i) ≡ origin A.t i
  agrees i = snd (index B.t (keep (used A.t i)))

  unique : ∀ i j → origin B.t j ≡ origin A.t i → j ≡ image i
  unique i j e = distinct B.t (e ∙ sym (agrees i))

  injective : Injective image
  injective {i} {j} e = distinct A.t (sym (agrees i) ∙ (cong (origin B.t) e ∙ agrees j))

  site : ∀ i → move image (magnitude i) ≡ magnitude (image i)
  site = atSite B.n (λ i → magnitude (image i))

  base : ∀ i → move image (A.n + i) ≡ B.n + i
  base = older B.n (λ i → magnitude (image i))

  checked : ∀ {x T} → ctx A.n ⊢ x ∶ T → ctx B.n ⊢ ren (move image) x ∶ ren (move image) T
  checked = renameTyped (typed image)

  reflects = Back.reflect image injective

  encoded : ∀ {k} (p : Member k xs) (q : Member k ys) → rename image (A.encode p) ≡ B.encode q
  encoded {text x} p q = refl
  encoded {natural x} p q = refl
  encoded {bytes x} p q = refl
  encoded {local s} p q = cong local (sym (unique (fst (index A.t p)) (fst (index B.t q))
    (snd (index B.t q) ∙ sym (snd (index A.t p)))))

  rebuild : ∀ {k} (p : Member k xs) (q : Member k ys) →
            ren (move image) (Read.term A.n (A.encode p)) ≡ Read.term B.n (B.encode q)
  rebuild p q = Keys.generated image (A.encode p) ∙ cong (Read.term B.n) (encoded p q)

module Together {S : Set} (same : (x y : S) → Decide (x ≡ y)) (xs ys : List (Key S)) where
  module Left = Include same xs (xs ++ ys) (onLeft ys)
  module Right = Include same ys (xs ++ ys) (onRight xs)

module Chain {S : Set} (same : (x y : S) → Decide (x ≡ y)) (xs ys zs : List (Key S))
             (xy : ∀ {s} → Member (local s) xs → Member (local s) ys)
             (yz : ∀ {s} → Member (local s) ys → Member (local s) zs)
             (xz : ∀ {s} → Member (local s) xs → Member (local s) zs) where
  module AB = Include same xs ys xy
  module BC = Include same ys zs yz
  module AC = Include same xs zs xz

  sameSite : ∀ i → BC.image (AB.image i) ≡ AC.image i
  sameSite i = AC.unique i _ (BC.agrees (AB.image i) ∙ AB.agrees i)

  agrees : Nat → Set
  agrees i = move BC.image (move AB.image i) ≡ move AC.image i

  site : ∀ i → agrees (magnitude i)
  site i = cong (move BC.image) (AB.site i) ∙
    (BC.site (AB.image i) ∙ (cong magnitude (sameSite i) ∙ sym (AC.site i)))

  base : ∀ i → agrees (AB.A.n + i)
  base i = cong (move BC.image) (AB.base i) ∙ (BC.base i ∙ sym (AC.base i))

  direct : ∀ t → ren (move BC.image) (ren (move AB.image) t) ≡ ren (move AC.image) t
  direct = renRen (move BC.image) (move AB.image) (move AC.image) (split AB.A.n agrees site base)

module Cases where
  open import FunctionConversion using (Empty; equal)
  open import LocalDefinitions using (raw)
  open import SiteBindings using (sameOrigin)
  open import ResolvedKeyConversion using (sameSite)
  import LocalSiteReplay as Local
  open Local.Owner Nat Nat Local.Anchor using (Origin; at)
  open F.Cases using (a; b)

  c : Key Origin
  c = local (at 5 7 (Local.brand Local.first) Local.first)

  xs = a ∷ b ∷ []
  ys = b ∷ a ∷ []
  zs = c ∷ b ∷ a ∷ a ∷ []

  -- The path through ys uses the first copy of a. The direct path uses the second.
  xy : ∀ {k} → Member k xs → Member k ys
  xy here = later here
  xy (later here) = here

  yz : ∀ {k} → Member k ys → Member k zs
  yz here = later here
  yz (later here) = later (later here)

  xz : ∀ {k} → Member k xs → Member k zs
  xz here = later (later (later here))
  xz (later here) = later here

  module C = Chain sameOrigin xs ys zs xy yz xz

  swaps : C.AB.image first ≡ next first
  swaps = refl

  extra : C.AC.image first ≡ next (next first)
  extra = refl

  underLambda : ren (move C.AC.image) (Lam (var 2) (var 3) (var 1)) ≡ Lam (var 3) (var 4) (var 3)
  underLambda = refl

  viaBoth : ren (move C.BC.image) (ren (move C.AB.image) (Read.term 2 (local first))) ≡
            Read.term 3 (local (next (next first)))
  viaBoth = C.direct (Read.term 2 (local first)) ∙ C.AC.rebuild here (later (later here))

  -- A typed map that merges sites can turn two distinct variables into equal terms.
  collapse : Fin 2 → Fin 1
  collapse _ = first

  after : In (env (ctx 1)) (ren (move collapse) (var 0)) (ren (move collapse) (var 1))
  after = raw equal

  before : In (env (ctx 2)) (var 0) (var 1) → Empty
  before e with sameSite 2 first (next first) e
  ... | ()
