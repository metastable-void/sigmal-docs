{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module SiteWitnesses where

open import Agda.Builtin.Nat using (_+_)
open import Agda.Builtin.Sigma using (fst; _,_)
open import FunctionTerms
open import FunctionConversion using (U; Empty; Both; both)
open import FunctionTyping using (Valid; param; param✓; Assigns; Lookup; env; _⊢_∶_; variable′; universe′; substitute)
open import FunctionChecking using (lookup; yes; Decide)
open import LocalDefinitions using (In; raw; equality; expanded; substIn; fromExpanded; expand)
open import ProfileAssumptions using (Witnesses; base; add; assignment)
open import OptionWire using (Fin; first; next)
open import IntegerConversions using (magnitude)
open import ResidueWidths using (same-index)
open import ClosedSymbols using (Key; text; natural; bytes; local)
open import SiteParameters using (Injective)
open import RecordKeyReplay using (Member)
import FieldKeyContext
open import NeutralConversion using (decompose; argument; bound; module FreshFamily)
open import JointLevelComparison using (left; right)
open import Agda.Builtin.Unit using (tt)
open import KeyPayloadTyping using (checked; Γ; key; sequence; points; module Literals)
open Literals using (textTrees; byteTrees)
import FiniteSums as D
import KeyPayloads as P
import KeyPayloadConversion as K
import ResolvedKeyConversion as R
open R using (ctx; valid; carrier; up; count; number; typed; module Read)

-- Count is at 21 before adding the site type and at 22 after it.
Δ = fst checked
countType = var 21

prefix : ∀ {C} → Valid (param C (U 0)) → Valid C
prefix (param✓ p _) = p

formed : Δ ⊢ countType ∶ U 0
formed = at 21 refl
  where
  at : ∀ i {T} {p : Lookup Δ i T} → lookup Δ i ≡ yes (T , p) → Δ ⊢ var i ∶ T
  at i {p = p} _ = variable′ p

code : Nat → Term
code i = sub (single countType) (count i)

-- The newest site is first. All older declarations keep their original meanings.
put : ∀ {n} → (Fin n → Nat) → Sub
put {zero} f = single countType
put {suc n} f = consSub (code (f first)) (put (λ i → f (next i)))

typeAt : ∀ {n} (f : Fin n → Nat) → put f n ≡ countType
typeAt {zero} f = refl
typeAt {suc n} f = typeAt (λ i → f (next i))

siteAt : ∀ {n} (f : Fin n → Nat) i → put f (magnitude i) ≡ code (f i)
siteAt f first = refl
siteAt f (next i) = siteAt (λ j → f (next j)) i

root : Witnesses Δ Γ suc (single countType)
root = add (base (prefix (valid 0))) (universe′ 0) formed

witnesses : ∀ {n} (f : Fin n → Nat) → Witnesses Δ (ctx n) (λ i → n + suc i) (put f)
witnesses {zero} f = root
witnesses {suc n} f = add (witnesses rest) (carrier n) here
  where
  rest : Fin n → Nat
  rest i = f (next i)
  here : Δ ⊢ code (f first) ∶ put rest n
  here rewrite typeAt rest = substitute (assignment root) (number (f first))

onPrefix : ∀ {n} (f : Fin n → Nat) t → sub (put f) (up n t) ≡ sub (single countType) t
onPrefix {zero} f t = refl
onPrefix {suc n} f t = subRen (put f) suc (put rest) (λ _ → refl) (up n t) ∙ onPrefix rest t
  where
  rest : Fin n → Nat
  rest i = f (next i)

image : ∀ {n} → (Fin n → Nat) → Key (Fin n) → Term
image {n} f k = sub (put f) (Read.term n k)

checkedKey : ∀ {n} (f : Fin n → Nat) k → Δ ⊢ image f k ∶ sub (single countType) key
checkedKey {n} f k = change (onPrefix f key) (substitute (assignment (witnesses f)) (typed n k))
  where
  change : ∀ {t A B} → A ≡ B → Δ ⊢ t ∶ A → Δ ⊢ t ∶ B
  change refl t = t

-- Weakening back past the site type restores the indices of older constructors.
back : Term → Term
back t = ren suc (sub (single countType) t)

layout : ∀ a → back (P.carrier a) ≡ P.carrier a
layout D.single = refl
layout (D.double a) rewrite layout a = refl
layout (D.plus a b) rewrite layout a | layout b = refl

tree : ∀ a x → back (P.value a x) ≡ P.value a x
tree D.single tt = refl
tree (D.double a) (left x) rewrite layout a | tree a x = refl
tree (D.double a) (right x) rewrite layout a | tree a x = refl
tree (D.plus a b) (left x) rewrite layout a | layout b | tree a x = refl
tree (D.plus a b) (right x) rewrite layout a | layout b | tree b x = refl

trees : ∀ a xs → back (sequence a xs) ≡ sequence a xs
trees a [] rewrite layout a = refl
trees a (x ∷ xs) rewrite layout a | tree a x | trees a xs = refl

numeral : ∀ i → back (count i) ≡ count i
numeral zero = refl
numeral (suc i) rewrite numeral i = refl

appliedTag : Nat → Term
appliedTag i = App (App (App (var i) (P.seq P.point)) (P.seq P.octet)) (var 22)

parts : ∀ i j {x y} → expand (env Γ) i ≡ var i → expand (env Γ) j ≡ var j →
        In (env Γ) (App (appliedTag i) x) (App (appliedTag j) y) → Both (i ≡ j) (In (env Γ) x y)
parts i j p q e with expanded e
... | h rewrite p | q with decompose (K.four i) (K.four j) h
...   | argument (argument (argument (argument (bound _) _) _) _) eq = both refl (fromExpanded eq)

module Codes {n : Nat} (f : Fin n → Nat) where
  open Read n using (tag; payload)
  body : Key (Fin n) → Term
  body (local i) = count (f i)
  body (natural i) = count i
  body (text xs) = sequence points (textTrees xs)
  body (bytes xs) = sequence D.octet (byteTrees xs)

  payloadAt : ∀ k → ren suc (sub (put f) (payload k)) ≡ body k
  payloadAt (text xs) = cong (ren suc) (onPrefix f (sequence points (textTrees xs))) ∙ trees points (textTrees xs)
  payloadAt (bytes xs) = cong (ren suc) (onPrefix f (sequence D.octet (byteTrees xs))) ∙ trees D.octet (byteTrees xs)
  payloadAt (natural i) = cong (ren suc) (onPrefix f (count i)) ∙ numeral i
  payloadAt (local i) = cong (ren suc) (siteAt f i) ∙ numeral (f i)

  headAt : ∀ k → back (P.instanceAt (tag k)) ≡ appliedTag (tag k)
  headAt (text _) = refl
  headAt (bytes _) = refl
  headAt (natural _) = refl
  headAt (local _) = refl

  view : ∀ k → ren suc (image f k) ≡ App (appliedTag (tag k)) (body k)
  view k = cong₂ App (cong (ren suc) (onPrefix f (P.instanceAt (tag k))) ∙ headAt k) (payloadAt k)

  decode : ∀ a b → In (env Δ) (image f a) (image f b) →
           Both (tag a ≡ tag b) (In (env Γ) (body a) (body b))
  decode a b e = parts (tag a) (tag b) (R.rigid n a) (R.rigid n b)
    (change (view a) (view b) (FreshFamily.weaken e))
    where
    change : ∀ {x y u v} → x ≡ u → y ≡ v → In (env Γ) x y → In (env Γ) u v
    change refl refl eq = eq

  same : Injective f → ∀ a b → tag a ≡ tag b → In (env Γ) (body a) (body b) → a ≡ b
  same inj (text xs) (text ys) refl e = cong text (K.sameText xs ys
    (K.sameList points (textTrees xs) (textTrees ys) e))
  same inj (bytes xs) (bytes ys) refl e = cong bytes (K.sameBytes xs ys
    (K.sameList D.octet (byteTrees xs) (byteTrees ys) e))
  same inj (natural x) (natural y) refl e = cong natural (R.sameCount x y e)
  same inj (local i) (local j) refl e = cong local (inj (R.sameCount (f i) (f j) e))

  -- Only generated keys need the converse of substitution.
  Reflects = ∀ a b → In (env Δ) (image f a) (image f b) →
                     In (env (ctx n)) (Read.term n a) (Read.term n b)

  sufficient : Injective f → Reflects
  sufficient inj a b e with decode a b e
  ... | both p q = R.preserve n a b (same inj a b p q)

  together : ∀ i j → f i ≡ f j → image f (local i) ≡ image f (local j)
  together i j p = cong (App (sub (put f) (up n (P.instanceAt 12))))
    (siteAt f i ∙ (cong code p ∙ sym (siteAt f j)))

  necessary : Reflects → Injective f
  necessary ok {i} {j} eq with R.reflect n (local i) (local j)
    (ok (local i) (local j) (raw (equality (together i j eq))))
  ... | refl = refl

  forward : ∀ {t u} → In (env (ctx n)) t u → In (env Δ) (sub (put f) t) (sub (put f) u)
  forward = substIn (put f) (Assigns.equations (assignment (witnesses f)))

numbering : ∀ n → Codes.Reflects (magnitude {n})
numbering n = Codes.sufficient magnitude λ {i} {j} → same-index i j

-- The record checker uses a single table for both sides of the comparison.
module Labels {S : Set} (eq : (x y : S) → Decide (x ≡ y)) (keys : List (Key S)) where
  open FieldKeyContext.Fields eq keys using (n; encode; label; converts; module Names)

  Same : ∀ {k j} → Member k keys → Member j keys → Set
  Same p q = In (env Δ) (image magnitude (encode p)) (image magnitude (encode q))

  recover : ∀ {k j} (p : Member k keys) (q : Member j keys) → Same p q → Names.slot p ≡ Names.slot q
  recover p q e = label p q (numbering n (encode p) (encode q) e)

  keep : ∀ {k j} (p : Member k keys) (q : Member j keys) → Names.slot p ≡ Names.slot q → Same p q
  keep p q e = Codes.forward magnitude (converts p q e)

module Limits where
  collapse : Codes.Reflects {2} (λ _ → 0) → Empty
  collapse ok with Codes.necessary (λ _ → 0) ok {first} {next first} refl
  ... | ()

  -- S and Count are different types until the witness replaces S with Count.
  before : In (env Γ) (var 0) (var 22) → Empty
  before e with R.sameVariable {0} {22} (expanded e)
  ... | ()

  after : sub (single countType) (var 0) ≡ sub (single countType) (var 22)
  after = refl
