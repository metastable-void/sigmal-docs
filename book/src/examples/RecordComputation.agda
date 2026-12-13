{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordComputation where

open import Agda.Builtin.Bool using (true; false)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawTerms true
open import RawConversion true
import LiteralExchange as X
open import RecordReduction using (Distinct; extend; later-key)
import RecordReduction as RR
open import RecordChildren using (seen-now; still-seen)
import FunctionTerms as F
import FunctionConversion as C
open import FunctionChecking using (module Rules)
open import FunctionNormalization using (module WithBudget)
open import FunctionTyping using (Valid; param✓; atLevel; Assigns; typeFormed; Formed; _⊢_∶_; variable′)
open import RecordFieldComparison using (Field; labelled; keys; Telescope; end; bind; contains; module Using)
import RecordFieldComparison as Row
open import RecordLiteralChecking using (Member; here; later; Layout; entry; empty; Remove; Checked; selected;
                                         restore; source-at; module Variable)
import RecordLiteralChecking as L
open Variable using (opened; fill; specialize; Access)

-- Keep both annotations of a checked lambda when adding the record forms.
embed : F.Term → Term
embed (F.var i) = var i
embed (C.U i) = U i
embed (F.node (F.constant c) F.end) = node (constant c) end
embed (F.Pi A B) = Pi (embed A) (embed B)
embed (F.Lam A B t) = Lam (embed A) (embed B) (embed t)
embed (F.App f a) = App (embed f) (embed a)
embed (F.Let A v t) = Let (embed A) (embed v) (embed t)

raise : ∀ {ρ θ : Ren} → (∀ i → ρ i ≡ θ i) → ∀ i → liftR inner ρ i ≡ F.liftR F.inner θ i
raise eq zero = refl
raise eq (suc i) = cong suc (eq i)

renamed : ∀ {ρ θ : Ren} → (∀ i → ρ i ≡ θ i) → ∀ t → ren ρ (embed t) ≡ embed (F.ren θ t)
renamed eq (F.var i) = cong var (eq i)
renamed eq (C.U i) = refl
renamed eq (F.node (F.constant c) F.end) = refl
renamed eq (F.Pi A B) rewrite renamed eq A | renamed (raise eq) B = refl
renamed eq (F.Lam A B t) rewrite renamed eq A | renamed (raise eq) B
                             | renamed (raise eq) t = refl
renamed eq (F.App f a) rewrite renamed eq f | renamed eq a = refl
renamed eq (F.Let A v t) rewrite renamed eq A | renamed eq v | renamed (raise eq) t = refl

-- A parallel step computes all occurrences of earlier projections at once.
Fills : Sub → F.Sub → Set
Fills π σ = ∀ i → π i ⇒ embed (σ i)

under : ∀ {π σ} → Fills π σ → Fills (liftS inner π) (F.liftS F.inner σ)
under h zero = atom
under {σ = σ} h (suc i) rewrite sym (renamed {suc} {suc} (λ _ → refl) (σ i)) = renStep suc (h i)

computes : ∀ {π σ} → Fills π σ → ∀ t → sub π (embed t) ⇒ embed (F.sub σ t)
computes h (F.var i) = h i
computes h (C.U i) = keep done
computes h (F.node (F.constant c) F.end) = keep done
computes h (F.Pi A B) = keep (computes h A ▸ computes (under h) B ▸ done)
computes h (F.Lam A B t) = keep (computes h A ▸ computes (under h) B ▸ computes (under h) t ▸ done)
computes h (F.App f a) = keep (computes h f ▸ computes h a ▸ done)
computes h (F.Let A v t) = keep (computes h A ▸ computes h v ▸ computes (under h) t ▸ done)

values : (xs : List Field) → Fields (slots (keys xs))
values [] = end
values (labelled _ v ∷ xs) = embed v ▹ values xs

record-at : Term → List Field → Term
record-at R xs = Rec on (keys xs) R (values xs)

locate : ∀ {xs k v} → Distinct (keys xs) → Member k v xs →
         Σ (Select k (keys xs)) (λ p → pick p (values xs) ≡ embed v)
locate (extend a d) here = first refl a , refl
locate (extend a d) (later {f = labelled _ _} m) with locate d m
... | p , e = skip (later-key a p) p , e

reads : ∀ {xs k v} R → Distinct (keys xs) → Member k v xs →
        One (Get on k (record-at R xs)) (embed v)
reads R d m with locate d m
... | p , e rewrite sym e = contractGet p

-- The checker forbids a repeated declaration. Layout removes exactly one
-- initializer per field and requires an empty remainder.
record Unique (seen : List Nat) (xs : List Field) : Set where
  pattern
  constructor unique
  field
    distinct : Distinct (keys xs)
    avoids : ∀ k → contains k seen ≡ true → Absent k (keys xs)
open Unique

insert : ∀ {k v xs ys j} → Remove k v xs ys → (j ≡ k → Empty) →
         Absent j (keys ys) → Absent j (keys xs)
insert L.first n a = miss n a
insert (L.skip p) n (miss f a) = miss f (insert p n a)

restoreDistinct : ∀ {k v xs ys} → Remove k v xs ys → Absent k (keys ys) →
                  Distinct (keys ys) → Distinct (keys xs)
restoreDistinct L.first a d = extend a d
restoreDistinct (L.skip p) (miss n a) (extend f d) =
  extend (insert p (λ e → n (sym e)) f) (restoreDistinct p a d)

different : ∀ j k seen → contains j seen ≡ true → contains k seen ≡ false → j ≡ k → Empty
different j .j seen a b refl rewrite a with b
... | ()

restoreUnique : ∀ {seen k v xs ys} → contains k seen ≡ false → Remove k v xs ys →
                Unique (k ∷ seen) ys → Unique seen xs
restoreUnique {seen} {k} fresh r (unique d h) =
  unique (restoreDistinct r (h k (seen-now k seen)) d)
    (λ j e → insert r (different j k seen e fresh) (h j (still-seen j k seen e)))

projections : ∀ {Γ} → Telescope Γ → Term → Sub → Sub
projections end r π = π
projections (bind k _ tail) r π = projections tail r (consSub (Get on k r) π)

agree : ∀ {Γ xs π σ} {T : Telescope Γ} (l : Layout T xs) r → Fills π σ →
        (∀ {k v} → Member k v xs → One (Get on k r) (embed v)) →
        Fills (projections T r π) (fill σ l)
agree empty r h at-key = h
agree (entry p rest) r h at-key = agree rest r
  (λ { zero → parallel (at-key (selected p)) ; (suc i) → h i })
  (λ m → at-key (restore p m))

-- Each intermediate list is another permutation of the checked input.
ordered : ∀ {xs ys} R → L.Order xs ys → (∀ {zs} → L.Order xs zs → Distinct (keys zs)) →
          X.Permutes (record-at R xs) (record-at R ys)
ordered R L.same h = stop
ordered R (L.swap {labelled i v} {labelled j w} {xs}) h with h L.same
... | extend (miss n _) _ = X.exchange (X.adjacent n) (X.unchanged R)
    (X.unchanged-fields (values (labelled i v ∷ labelled j w ∷ xs))) then stop
ordered R (L.under {labelled i v} q) h = X.prefix i (embed v) (ordered R q λ p →
  tail (h (L.under p)))
  where
    tail : ∀ {ks} → Distinct (i ∷ ks) → Distinct ks
    tail (extend _ d) = d
ordered R (L.followedBy p q) h = append (ordered R p h) (ordered R q λ e → h (L.followedBy p e))

module Validate (budget : Nat) where
  open Using (WithBudget.service budget) using (check; inspect)

  unique-keys : ∀ {Γ T xs} (g : Valid Γ) seen fields → check g seen fields ≡ Row.done T →
                Layout T xs → Unique seen xs
  unique-keys g seen [] refl empty = unique RR.empty (λ _ _ → none)
  unique-keys g seen (labelled k A ∷ fields) eq l with contains k seen in fresh
  ... | true with eq
  ...   | ()
  unique-keys g seen (labelled k A ∷ fields) eq l | false
    with inspect (Rules.formationOf g (Rules.infer g A)) | eq
  ... | Row.invalid | ()
  ... | Row.pending | ()
  ... | Row.done (atLevel i a) | e with check (param✓ g a) (k ∷ seen) fields in checked | e
  ...   | Row.invalid | ()
  ...   | Row.pending | ()
  ...   | Row.done tail | refl with l
  ...     | entry p rest = restoreUnique fresh p (unique-keys (param✓ g a) (k ∷ seen) fields checked rest)

  module Literal {Γ Δ T xs σ} (g : Valid Γ) fields (ok : check g [] fields ≡ Row.done T)
                 (l : Layout T xs) (m : Assigns Γ Δ σ) (full : Checked Δ σ T l) (R : Term) where
    r = record-at R xs
    π = projections T r (λ i → embed (σ i))
    τ = fill σ l

    all-keys = distinct (unique-keys g [] fields ok l)

    permutes : ∀ {ys} → L.Order xs ys → X.Permutes r (record-at R ys)
    permutes q = ordered R q λ e → distinct (unique-keys g [] fields ok (Σ.fst (L.reorder l e)))

    reduce : ∀ t → sub π (embed t) ⇒ embed (F.sub τ t)
    reduce = computes (agree l r (λ _ → stay _) (reads R all-keys))

    client : ∀ {t A} → opened T ⊢ t ∶ A → Δ ⊢ F.sub τ t ∶ F.sub τ A
    client = specialize m full

    module FieldAt {k} (p : Access k T) where
      v = τ (Access.index p)
      B = Access.type p

      contraction : One (Get on k r) (embed v)
      contraction = reads R all-keys (source-at (Access.literal p σ l))

      reordered : ∀ {ys} → L.Order xs ys → One (Get on k (record-at R ys)) (embed v)
      reordered order with L.reorder l order
      ... | new , same = reads R (distinct (unique-keys g [] fields ok new))
        (source-at (L.reorder-slot same (Access.literal p σ l)))

      checked : Δ ⊢ v ∶ F.sub τ B
      checked = client (variable′ (Access.binding p))

      formed : Valid Δ → Formed Δ (F.sub τ B)
      formed valid = typeFormed valid checked

      result-type : sub π (embed B) ⇒ embed (F.sub τ B)
      result-type = reduce B

module Example where
  open import Agda.Builtin.Unit using (tt)
  open import ProfileAssumptions using (assignment; base)
  open import BranchReplay using (extract)
  open L.Cases using (Γ; package; entries)
  open Using (WithBudget.service 0) using (check; inspect)

  g = extract (inspect (Rules.validateContext Γ)) tt
  T = extract (check g [] package) tt
  layout = extract (L.align T (entries (F.var 3))) tt
  m = assignment (base g)
  full = extract (L.Verify.values 0 g m T layout) tt
  field40 = extract (Variable.select 40 T) tt

  -- The annotation is an opaque raw name. The checker sees the actual row.
  open Validate.Literal 0 g package refl layout m full (node (constant 0) end)
  open FieldAt field40

  payload : One (Get on 40 r) (var 0)
  payload = contraction

  payload-type : App (Get on 30 r) (Get on 20 r) ⇒ App (var 1) (var 3)
  payload-type = result-type

  actual : Γ ⊢ F.var 0 ∶ F.App (F.var 1) (F.var 3)
  actual = checked
