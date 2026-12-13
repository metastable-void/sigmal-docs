{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module DeclarationOrder where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawTerms true
open import RawConversion true using (Both; both; stop; _then_)
open import RawExchange true
open import DeclarationCode hiding (Related)
open import CheckedCodes using (declaration)
open import RawDefinitions true using (expand; assume; In; fullExpansion; raw; equality; unfolds)
  renaming (empty to base)
open import RawTyping true using (Valid; env; Row; subRow)
open import RecordHeads using (assignment)
open import CompareDeclarations using (Agree)
import RecordCorrespondence as Old
open import NestedFields using (assemble; Maps; entry)
open import NestedConversion using (Meets; join; push)

reorder : ∀ {js ks xs ys} (s : Swap js ks) → Codes xs ys → Codes (swap s xs) (swap s ys)
reorder (adjacent _) (a ∷′ b ∷′ cs) = b ∷′ a ∷′ cs
reorder (after s) (a ∷′ cs) = a ∷′ reorder s cs

module MapTerms = Map terms Related (λ h i → h i) under

mutual
  exchangeCode : ∀ {t u a} → Code t a → Across t u → Σ Term (λ b → Both (Code u b) (Across a b))
  exchangeCode index leaf = _ , both index leaf
  exchangeCode (plain f xs) (node′ p) with exchangeFields xs p
  ... | _ , both ys q = _ , both (plain f ys) (node′ q)
  exchangeCode (plain value (r ∷′ xs)) (exchange s p ps) with exchangeCode r p | exchangeFields xs ps
  ... | _ , both a q | _ , both ys qs =
    _ , both (plain value (a ∷′ reorder s ys)) (exchange s q qs)
  exchangeCode (record′ h) p with exchangeTable h p
  ... | _ , both d q =
    _ , both (record′ d) (node′ (unchanged _ ∥ node′ (unchanged _ ∥ q) ∥ nil))

  exchangeFields : ∀ {ds} {ts us xs : Fields ds} → Codes ts xs → Pairs ts us →
                   Σ (Fields ds) (λ ys → Both (Codes us ys) (Pairs xs ys))
  exchangeFields empty nil = _ , both empty nil
  exchangeFields (a ∷′ xs) (p ∥ ps) with exchangeCode a p | exchangeFields xs ps
  ... | _ , both b q | _ , both ys qs = _ , both (b ∷′ ys) (q ∥ qs)

  exchangeTable : ∀ {R S ks xs} → Table R ks xs → Across R S →
                  Σ (Fields (slots ks)) (λ ys → Both (Table S ks ys) (Pairs xs ys))
  exchangeTable blank (node′ nil) = _ , both blank nil
  exchangeTable (add {k} n a d) (node′ (p ∥ q ∥ nil)) with exchangeCode a p | exchangeTable d q
  ... | _ , both b r | _ , both e s = _ , both (add n b e)
    (renamed suc r ∥ MapTerms.children {pin k} {pin k} (λ i → unchanged _) s)

transport : ∀ {t u a} → Code t a → Permutes t u → Σ Term (λ b → Both (Code u b) (Permutes a b))
transport h stop = _ , both h stop
transport h (p then ps) with exchangeCode h p
... | _ , both d q with transport d ps
...   | _ , both e qs = _ , both e (q then qs)

-- Existing successful conversions still succeed. Their intermediate
-- terms need not have a row code, so use only the two forward paths.
extends : ∀ {t u a b} → Code t a → Code u b → Converts t u → Meets t u
extends h g c with meet-up-to-order c
... | via l p r with push h l | push g r
...   | _ , both d _ | _ , both e _ with transport d p
...     | _ , both f q rewrite unique f e = join l d q e r

-- The outer comparison uses one fresh variable. With all local
-- definitions expanded, the remaining assumption unfolds nothing.
unchangedIndex : ∀ i → expand (assume base) i ≡ var i
unchangedIndex zero = refl
unchangedIndex (suc i) = refl

noDefinitions : ∀ {t u} → In (assume base) t u → Converts t u
noDefinitions {t} {u} p with fullExpansion p
... | q rewrite subId _ unchangedIndex t | subId _ unchangedIndex u = q

liftMap : ∀ {R S ks ls xs ys} → Table R ks xs → Table S ls ys → Old.Maps base R S → Maps R S
liftMap h g f a with f a
... | B , both b p with entry (Rename.table {suc} refl h) index a | entry (Rename.table {suc} refl g) index b
...   | _ , c | _ , d = B , both b (extends c d (noDefinitions p))

previous : ∀ {Γ ks ls R S i j} → Valid Γ → Row on Γ ks R i → Row on Γ ls S j →
           Agree (env Γ) R S → Meets (sub (expand (env Γ)) R) (sub (expand (env Γ)) S)
previous {Γ} {R = R} {S} g r s (both f b) with declaration (subRow (assignment g) r) | declaration (subRow (assignment g) s)
... | _ , h | _ , k = assemble h k
  (liftMap h k (Old.specialize {S = S} (expand (env Γ)) (λ p → raw (equality (unfolds p))) r f))
  (liftMap k h (Old.specialize {S = R} (expand (env Γ)) (λ p → raw (equality (unfolds p))) s b))
