{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module PreludeStrings where

import PreludeLists as Lists
import PreludeLink as L
import StringKeyAdapter as Adapter
import KeyPayloadTyping as K
import TextList as T
import SequenceKeys as S
import PreludeWrappers as W

open import Agda.Builtin.Nat using () renaming (Nat to Bound)

module Source (n : Bound) where
  open import Agda.Builtin.Nat using (_+_)
  open import FunctionTerms
  open import FunctionConversion using (U; equal; Empty; variableHead)
  open import FunctionTyping
  open import LocalDefinitions using (In; localPi; raw; reverse; expanded; expand)
  open import NeutralConversion using (module FreshFamily; lastArgument)
  open import KeyPayloadConversion using (three)
  open import KeyPayloads using (instanceAt)
  open import ResolvedKeyConversion using (siteHead; sameVariable; up)
  open import ByteArguments using (raise)
  module P = Lists.At n

  symType : P.both ⊢ var 41 ∶ U 0
  symType = raise 11 P.both {L.target} refl L.symType
  siteType : P.both ⊢ var 46 ∶ U 0
  siteType = renameTyped (L.include 46 P.both {K.Γ} refl) (K.slot 0 refl)

  text = P.seq P.scalar
  bytes = P.seq P.index
  textType : P.both ⊢ text ∶ U 0
  textType = renameTyped P.useText (substitute T.Checked.loaded Adapter.Source.listType)
  byteType : P.both ⊢ bytes ∶ U 0
  byteType = renameTyped P.useBytes (substitute P.Instance.loaded Adapter.Source.listType)
  textKey = ren P.fromText T.Checked.adapter
  byteKey = ren P.fromBytes (sub P.Instance.σ₄ S.adapter)
  useAlias : ∀ {A f} → P.both ⊢ A ∶ U 0 → P.both ⊢ f ∶ Pi A (ren suc P.key) →
             P.both ⊢ f ∶ Pi A (var 42)
  useAlias a p = convert p (product a (renameTyped weakenP symType))
    (localPi (raw equal) (FreshFamily.weaken (reverse P.symAlias)))

  -- Distinct site parameters supply the two wrapper brands.
  Γ = param (param P.both (var 46)) (var 47)
  old : ∀ {t A} → P.both ⊢ t ∶ A → Γ ⊢ up 2 t ∶ up 2 A
  old = raise 2 Γ {P.both} refl
  valid : Valid Γ
  valid = param✓ (param✓ P.valid siteType) (renameTyped weakenP siteType)
  site = ren (λ i → 48 + i) (instanceAt 12)
  brand : ∀ {i} → Γ ⊢ var i ∶ var 48 → Γ ⊢ App site (var i) ∶ var 43
  brand p = convert (apply′ (renameTyped (L.include 48 Γ {K.Γ} refl) (siteHead 0)) p)
    (old symType) (FreshFamily.weaken (FreshFamily.weaken (reverse P.symAlias)))

  different : ∀ i j → expand (env Γ) i ≡ var i → expand (env Γ) j ≡ var j → (i ≡ j → Empty) →
    In (env Γ) (App site (var i)) (App site (var j)) → Empty
  different i j p q neq e with expanded (lastArgument (three 60) (three 60) e)
  ... | h rewrite p | q = neq (sameVariable h)

  distinct : In (env Γ) (App site (var 1)) (App site (var 0)) → Empty
  distinct = different 1 0 refl refl (λ ())

  -- Thirteen entries separate this context from the CString installation.
  cString = ren (λ i → 13 + i) L.carrier
  atSite : Nat → Term
  atSite i = App (var 15) (App site (var i))

  notText : In (env Γ) cString (atSite 1) → Empty
  notText e = different 17 1 refl refl (λ ()) (lastArgument (variableHead 15) (variableHead 15) e)
  notBytes : In (env Γ) cString (atSite 0) → Empty
  notBytes e = different 17 0 refl refl (λ ()) (lastArgument (variableHead 15) (variableHead 15) e)

open import Agda.Builtin.Bool using (true)
import FunctionTyping as FT
import FunctionTerms as F
import FunctionEmbedding as E
open import TargetEmbedding using (embed)
open import RawTerms true
open import RawTyping true
open import RecordImports using (images)

-- Reflect brand conversion before removing the four wrapper declarations.
module Rigid where
  open import RawConversion true using (U; Steps; stop; _then_; keep; atom; _▸_; done)
  open import RawExchange true using (Converts; meet-up-to-order; via; Permutes; leaf; node′; _∥_; nil; sufficient)
  open import RawDefinitions true using (In; assume; substIn; supply; dropRaised; fullExpansion; fromFull)

  -- A rigid family applied to its brand and payload keeps its head during reduction.
  data Trace (i : Nat) (b : Term) : Term → Set where
    path : ∀ {c r} → Steps b c → Trace i b (App (App (var i) c) r)

  follow : ∀ {i b r t} → Steps (App (App (var i) b) r) t → Trace i b t
  follow stop = path stop
  follow (keep (keep (atom ▸ p ▸ done) ▸ _ ▸ done) then ps) with follow ps
  ... | path steps = path (p then steps)

  order : ∀ {i j b c r s} → Permutes (App (App (var i) b) r) (App (App (var j) c) s) → Permutes b c
  order stop = stop
  order (node′ (node′ (leaf ∥ p ∥ nil) ∥ _ ∥ nil) then ps) = p then order ps

  recover : ∀ {i j b c r s} → Converts (App (App (var i) b) r) (App (App (var j) c) s) → Converts b c
  recover p with meet-up-to-order p
  ... | via l h r with follow l | follow r
  ...   | path a | path b = sufficient (via a (order h) b)

  lower : ∀ {Γ} b c → In (assume Γ) (ren suc b) (ren suc c) → In Γ b c
  lower b c p with substIn (single (U 0)) (supply (U 0)) p
  ... | q rewrite dropRaised (U 0) b | dropRaised (U 0) c = q

  raise : Term → Term
  raise t = ren suc (ren suc (ren suc (ren suc t)))

  brands : ∀ {Γ} b c {r s} → In (assume (assume (assume (assume Γ))))
    (App (App (var 3) (raise b)) r) (App (App (var 3) (raise c)) s) → In Γ b c
  brands b c p = lower b c (lower (ren suc b) (ren suc c)
    (lower (ren suc (ren suc b)) (ren suc (ren suc c))
     (lower (ren suc (ren suc (ren suc b))) (ren suc (ren suc (ren suc c)))
      (fromFull (recover (fullExpansion p))))))

open Rigid using (raise; brands)
open import FunctionConversion using () renaming (Empty to Impossible)

-- Keep the converter bodies abstract during substitution, then use the checked terms.
module Open (n : Nat) (f h : F.Term)
    (p : Lists.At.both n FT.⊢ f ∶ F.Pi (Source.text n) (F.ren suc (Lists.At.key n)))
    (q : Lists.At.both n FT.⊢ h ∶ F.Pi (Source.bytes n) (F.ren suc (Lists.At.key n))) where
  module X = Source n
  module P = X.P
  lift : F.Term → Term
  lift t = embed (F.ren suc (F.ren suc t))

  mark : Nat → Term
  mark i = embed (F.App X.site (F.var i))

  σ = images W.inputs (lift h ∷ lift f ∷ lift X.bytes ∷ lift X.text ∷
    mark 0 ∷ mark 1 ∷ var 43 ∷ [])

  args : Assigns W.inputs (E.context X.Γ) σ
  args = assignParam (assignParam (assignParam (assignParam (assignParam (assignParam
    (assignParam Adapter.Link.vacant (E.typed {Γ = X.Γ} (X.old X.symType)))
    (E.typed {Γ = X.Γ} (X.brand (FT.variable′ (FT.skipP FT.hereP)))))
    (E.typed {Γ = X.Γ} (X.brand (FT.variable′ FT.hereP))))
    (E.typed {Γ = X.Γ} (X.old X.textType))) (E.typed {Γ = X.Γ} (X.old X.byteType)))
    (E.typed {Γ = X.Γ} (X.old (X.useAlias X.textType p))))
    (E.typed {Γ = X.Γ} (X.old (X.useAlias X.byteType q)))

  module D = W.Install (E.valid {Γ = X.Γ} X.valid) args
  open D using (θ; dst; valid; textSort; byteSort; textFn; byteFn) public

  -- Both empty lists use Nil at their respective element types.
  liftFour : ∀ {t A} → E.context X.Γ ⊢ t ∶ A →
    dst ⊢ raise t ∶ raise A
  liftFour p = renameTyped weakenP (renameTyped weakenP (renameTyped weakenP (renameTyped weakenP p)))

  module Empty = D.Use (raise (lift (P.empty P.scalar))) (raise (lift (P.empty P.index)))
    (liftFour (E.typed {Γ = X.Γ} (X.old P.textNil))) (liftFour (E.typed {Γ = X.Γ} (X.old P.byteNil)))

  -- Vary the payload freely. The byte brand alone rules out this text value.
  reject : ∀ {R} → dst ⊢ sub Empty.τ W.asText ∶ App (App (var 3) (raise (mark 0))) R → Impossible
  reject {R} r = X.distinct (E.reflectIn X.Γ (F.App X.site (F.var 1)) (F.App X.site (F.var 0))
    (brands {Γ = env (E.context X.Γ)} (mark 1) (mark 0)
      (unique {Γ = dst} {t = sub Empty.τ W.asText} {A = sub θ W.Text}
        {B = App (App (var 3) (raise (mark 0))) R} Empty.textString r)))

  rejectCopy : dst ⊢ sub Empty.τ W.asText ∶ sub θ W.copy → Impossible
  rejectCopy = reject

  rejectBytes : dst ⊢ sub Empty.τ W.asText ∶ sub θ W.ByteString → Impossible
  rejectBytes = reject

module At (n : Nat) = Open n (Source.textKey n) (Source.byteKey n) (Lists.At.textKey n) (Lists.At.byteKey n)
module Standard = At 256
