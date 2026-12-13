{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module LabelConversion where

open import Agda.Builtin.Bool using (true)
open import RawTerms true
open import RawConversion true using (_⇒_; _⇒ᶠ_; atom; beta; zeta; projectβ; keep; done; _▸_)
open import RawExchange true using (Across; Pairs; Swap; adjacent; after; swap; leaf; node′; exchange; nil; _∥_)
open import RawTyping true using (Context; param; local; env) renaming (nil to closed)
open import RawDefinitions true using (expand)
open import NestedTransport using (map)
open import NestedConversion using (Meets; join)
open import NestedApplications using (In)
import DeclarationCode as C
open C using (Code; Codes; Table; index; plain; record′; blank; add; empty; _∷′_; pin)
open import FieldLabels

module Change (f : Labels) (inj : Injective f) where
  open Source f
  module D = CodeMap f
  open Keys f inj

  mutual
    parallel : ∀ {t u} → t ⇒ u → term t ⇒ term u
    parallel atom = atom
    parallel (beta {t′ = t} {a′ = a} p q) rewrite singleAt t a = beta (parallel p) (parallel q)
    parallel (zeta {v′ = v} {t′ = t} p q) rewrite singleAt t v = zeta (parallel p) (parallel q)
    parallel (projectβ {on} {on} {ks = ks} {ys = ys} p h) rewrite selected p ys =
      projectβ (select p) (children ks h)
    parallel (keep {universe _} done) = keep done
    parallel (keep {constant _} done) = keep done
    parallel (keep {pi} (a ▸ b ▸ done)) = keep (parallel a ▸ parallel b ▸ done)
    parallel (keep {lam} (a ▸ b ▸ t ▸ done)) = keep (parallel a ▸ parallel b ▸ parallel t ▸ done)
    parallel (keep {app} (t ▸ x ▸ done)) = keep (parallel t ▸ parallel x ▸ done)
    parallel (keep {def} (a ▸ v ▸ t ▸ done)) = keep (parallel a ▸ parallel v ▸ parallel t ▸ done)
    parallel (keep {rowEnd on} done) = keep done
    parallel (keep {rowField on _} (a ▸ b ▸ done)) = keep (parallel a ▸ parallel b ▸ done)
    parallel (keep {project on _} (t ▸ done)) = keep (parallel t ▸ done)
    parallel (keep {literal on ks} (t ▸ xs)) = keep (parallel t ▸ children ks xs)

    children : ∀ ks {xs ys} → xs ⇒ᶠ ys → entries ks xs ⇒ᶠ entries ks ys
    children [] done = done
    children (_ ∷ ks) (p ▸ ps) = parallel p ▸ children ks ps

  -- Direct codes have no declaration nodes. Every rowField in a code
  -- therefore belongs to mark, even inside a nested annotation.
  mutual
    code : ∀ {t a} → Code t a → Code (term t) (D.term a)
    code index = index
    code (plain C.atom empty) = plain C.atom empty
    code (plain C.sort empty) = plain C.sort empty
    code (plain C.product (a ∷′ b ∷′ empty)) = plain C.product (code a ∷′ code b ∷′ empty)
    code (plain C.function (a ∷′ b ∷′ t ∷′ empty)) = plain C.function (code a ∷′ code b ∷′ code t ∷′ empty)
    code (plain C.apply (t ∷′ x ∷′ empty)) = plain C.apply (code t ∷′ code x ∷′ empty)
    code (plain C.bind (a ∷′ v ∷′ t ∷′ empty)) = plain C.bind (code a ∷′ code v ∷′ code t ∷′ empty)
    code (plain (C.value {ks}) (t ∷′ xs)) = plain C.value (code t ∷′ codes ks xs)
    code (plain C.read (t ∷′ empty)) = plain C.read (code t ∷′ empty)
    code (record′ h) = record′ (table h)

    codes : ∀ ks {xs ys} → Codes xs ys → Codes (entries ks xs) (D.entries ks ys)
    codes [] empty = empty
    codes (_ ∷ ks) (t ∷′ xs) = code t ∷′ codes ks xs

    table : ∀ {R ks xs} → Table R ks xs → Table (term R) (keys f ks) (D.entries ks xs)
    table blank = blank
    table (add {k} {a = u} {ks} {xs} n a h)
      rewrite D.rename suc u | D.replaceEntries {pin k} {pin (f k)}
        (λ { zero → refl ; (suc zero) → refl ; (suc (suc _)) → refl }) ks xs =
      add (absent n) (code a) (table h)

  move : ∀ {js ks} → Swap js ks → Swap (keys f js) (keys f ks)
  move (adjacent n) = adjacent (λ e → n (inj e))
  move (after s) = after (move s)

  commutes : ∀ {js ks} (s : Swap js ks) xs → D.entries ks (swap s xs) ≡ swap (move s) (D.entries js xs)
  commutes (adjacent _) (_ ▹ _ ▹ _) = refl
  commutes (after s) (_ ▹ xs) rewrite commutes s xs = refl

  mutual
    across : ∀ {t u} → Across t u → Across (D.term t) (D.term u)
    across leaf = leaf
    across (node′ {universe _} nil) = node′ nil
    across (node′ {constant _} nil) = node′ nil
    across (node′ {pi} (a ∥ b ∥ nil)) = node′ (across a ∥ across b ∥ nil)
    across (node′ {lam} (a ∥ b ∥ t ∥ nil)) = node′ (across a ∥ across b ∥ across t ∥ nil)
    across (node′ {app} (t ∥ x ∥ nil)) = node′ (across t ∥ across x ∥ nil)
    across (node′ {def} (a ∥ v ∥ t ∥ nil)) = node′ (across a ∥ across v ∥ across t ∥ nil)
    across (node′ {rowEnd on} nil) = node′ nil
    across (node′ {rowField on _} (a ∥ b ∥ nil)) = node′ (across a ∥ across b ∥ nil)
    across (node′ {project on _} (t ∥ nil)) = node′ (across t ∥ nil)
    across (node′ {literal on ks} (t ∥ xs)) = node′ (across t ∥ pairs ks xs)
    across (exchange {on} {js} {ys = ys} s p ps) rewrite commutes s ys =
      exchange (move s) (across p) (pairs js ps)

    pairs : ∀ ks {xs ys} → Pairs xs ys → Pairs (D.entries ks xs) (D.entries ks ys)
    pairs [] nil = nil
    pairs (_ ∷ ks) (x ∥ xs) = across x ∥ pairs ks xs

  convert : ∀ {t u} → Meets t u → Meets (term t) (term u)
  convert (join p a eq b q) = join (map term parallel p) (code a) (map D.term across eq) (code b) (map term parallel q)

context : Labels → Context → Context
context f closed = closed
context f (param Γ A) = param (context f Γ) (Source.term f A)
context f (local Γ A v) = local (context f Γ) (Source.term f A) (Source.term f v)

module Under (f : Labels) where
  open Source f

  expands : ∀ Γ → Related (expand (env Γ)) (expand (env (context f Γ)))
  expands closed i = refl
  expands (param Γ A) i = below (expands Γ) i
  expands (local Γ A v) zero = rename suc (sub (expand (env Γ)) v) ∙ cong (ren suc) (replace (expands Γ) v)
  expands (local Γ A v) (suc i) = rename suc (expand (env Γ) i) ∙ cong (ren suc) (expands Γ i)

  preserves : Injective f → ∀ Γ {t u} → In (env Γ) t u → In (env (context f Γ)) (term t) (term u)
  preserves inj Γ {t} {u} p with Change.convert f inj p
  ... | q rewrite replace (expands Γ) t | replace (expands Γ) u = q
