{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module JointNaturalLevels where

open import Agda.Builtin.Nat using (zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import FunctionTerms using (_≡_; refl; sym; cong; _∙_)
open import NaturalNormalForms using (Context; empty; extend; Var; nat; _⇒_; here; there)
open import NaturalEvaluation using (Term; var; z; s; app; lam; bind; recN)
open import NaturalConversion using (Map; _≈_; chain; walk; terms; names; lift; fromEq)
import NaturalConversion as C
open import OpenNaturalConversion using (nf; nfEq; normalize; result; renameEq; renameId)
import RecursiveLevels as R
import LevelModel as L

private variable
  Γ Δ : Context

More : Context → Context
More Γ = extend Γ nat

Table : Context → Set
Table Γ = R.Index (More Γ)

swap : Map Var (More (More Γ)) (More (More Γ))
swap here = there here
swap (there here) = here
swap (there (there x)) = there (there x)

transpose : Table Γ → Table Γ
transpose = walk names swap

together : Map Var (More (More Γ)) (More Γ)
together here = here
together (there x) = x

diagonal : Table Γ → R.Index Γ
diagonal = walk names together

assign : Map Term Γ Δ → Table Γ → Table Δ
assign σ = R.assign (lift terms σ)

private
  swapOuter : ∀ {A} (t : Term Γ A) →
    walk names swap (walk names there (walk names there t)) ≡ walk names there (walk names there t)
  swapOuter t =
    C.AfterRename.fusion names {υ = λ y → swap (there y)} (λ _ → refl) (walk names there t) ∙
    (C.AfterRename.fusion names {υ = λ y → there (there y)} (λ _ → refl) t ∙
     sym (C.AfterRename.fusion names {υ = λ y → there (there y)} (λ _ → refl) t))

  transposeAssign : (σ : Map Term Γ Δ) (t : Table Γ) →
                    transpose (assign σ t) ≡ assign σ (transpose t)
  transposeAssign {Γ} σ t =
    C.AfterSub.fusion names refl C.shiftRen {υ = λ x → lift terms (lift terms σ) (swap x)} point t ∙
    sym (C.AfterRename.fusion terms {υ = λ x → lift terms (lift terms σ) (swap x)} (λ _ → refl) t)
    where
    point : ∀ {A} (x : Var (More (More Γ)) A) →
            walk names swap (lift terms (lift terms σ) x) ≡ lift terms (lift terms σ) (swap x)
    point here = refl
    point (there here) = refl
    point (there (there x)) = swapOuter (σ x)

  diagonalAssign : (σ : Map Term Γ Δ) (t : Table Γ) →
                   diagonal (assign σ t) ≡ R.assign σ (diagonal t)
  diagonalAssign {Γ} σ t =
    C.AfterSub.fusion names refl C.shiftRen {υ = λ x → lift terms σ (together x)} point t ∙
    sym (C.AfterRename.fusion terms {υ = λ x → lift terms σ (together x)} (λ _ → refl) t)
    where
    point : ∀ {A} (x : Var (More (More Γ)) A) →
            walk names together (lift terms (lift terms σ) x) ≡ lift terms σ (together x)
    point here = refl
    point (there x) =
      C.AfterRename.fusion names {υ = λ y → y} (λ _ → refl) (lift terms σ x) ∙ renameId (lift terms σ x)

open R.Level

-- Retain a joint bound unless at least one variable drops out.
private
  drops : R.Level (More Γ) → R.Level (More Γ) → Bool
  drops (finite _) _ = true
  drops _ (finite _) = true
  drops _ _ = false

  unused : Table Γ → Bool
  unused t = drops (R.level t) (R.level (transpose t))

  one : ∀ (a : R.Level (More Γ)) k → drops a (finite k) ≡ true
  one (finite _) _ = refl
  one omega _ = refl
  one (supNat _) _ = refl

  keep : (σ : Map Term Γ Δ) (a b : R.Level (More Γ)) → drops a b ≡ true →
         drops (R.replay (lift terms σ) a) (R.replay (lift terms σ) b) ≡ true
  keep σ (finite _) _ _ = refl
  keep σ omega (finite _) _ = refl
  keep σ (supNat u) (finite k) _ =
    one (R.replay (lift terms σ) (supNat u)) (nf (R.assign σ k))

  survives : (σ : Map Term Γ Δ) (t : Table Γ) → unused t ≡ true → unused (assign σ t) ≡ true
  survives σ t p rewrite transposeAssign σ t | R.again (lift terms σ) t | R.again (lift terms σ) (transpose t) =
    keep σ (R.level t) (R.level (transpose t)) p

data Bound (Γ : Context) : Set where
  single : R.Level Γ → Bound Γ
  joint : Table Γ → Bound Γ

-- When one variable is unused, the diagonal contains every remaining input.
private
  select : Bool → Table Γ → Bound Γ
  select true t = single (R.level (diagonal t))
  select false t = joint (nf t)

bound : Table Γ → Bound Γ
bound t = select (unused t) t

stable : ∀ {t u : Table Γ} → t ≈ u → bound t ≡ bound u
stable {t = t} {u} p rewrite R.stable p | R.stable (renameEq swap p) = check (unused u)
  where
  check : ∀ b → select b t ≡ select b u
  check true = cong single (R.stable (renameEq together p))
  check false = cong joint (nfEq p)

replay : Map Term Γ Δ → Bound Γ → Bound Δ
replay σ (single l) = single (R.replay σ l)
replay σ (joint u) = bound (assign σ u)

again : (σ : Map Term Γ Δ) (t : Table Γ) → bound (assign σ t) ≡ replay σ (bound t)
again σ t with unused t in found
... | true rewrite survives σ t found | diagonalAssign σ t | R.again σ (diagonal t) = refl
... | false with normalize t
...   | result v p = stable (R.transport (lift terms σ) p)

private
  sameInput : (t : Table Γ) → diagonal (transpose t) ≡ diagonal t
  sameInput {Γ} t = C.AfterRename.fusion names {υ = together} point t
    where
    point : ∀ {A} (x : Var (More (More Γ)) A) → together (swap x) ≡ together x
    point here = refl
    point (there here) = refl
    point (there (there x)) = refl

  diagonalDrop : (k : R.Index Γ) → diagonal (R.raise k) ≡ k
  diagonalDrop k = C.AfterRename.fusion names {υ = λ x → x} (λ _ → refl) k ∙ renameId k

-- The diagonal is used only with a conversion that removes one of the two binders.
data Omission {Γ} (t : Table Γ) : Set where
  noColumn : ∀ k → t ≈ R.raise k → Omission t
  noRow : ∀ k → transpose t ≈ R.raise k → Omission t

omission : (t : Table Γ) → unused t ≡ true → Omission t
omission t with R.level t | R.read t | R.level (transpose t) | R.read (transpose t)
... | _ | R.constant k p | _ | _ = λ _ → noColumn k p
... | _ | _ | _ | R.constant k p = λ _ → noRow k p
... | omega | _ | omega | _ = λ ()
... | omega | _ | supNat _ | _ = λ ()
... | supNat _ | _ | omega | _ = λ ()
... | supNat _ | _ | supNat _ | _ = λ ()

-- Agreement with the unary rule for either surviving argument.
rows : ∀ {t : Table Γ} (k : R.Index Γ) → t ≈ R.raise k → bound t ≡ single (R.level k)
rows {t = t} k p rewrite R.independent k p =
  cong single (R.stable (chain (renameEq together p) (fromEq (diagonalDrop k))))

columns : ∀ {t : Table Γ} (k : R.Index Γ) → transpose t ≈ R.raise k → bound t ≡ single (R.level k)
columns {t = t} k p rewrite R.independent k p | one (R.level t) (nf k) =
  cong single (R.stable (chain (fromEq (sym (sameInput t)))
                          (chain (renameEq together p) (fromEq (diagonalDrop k)))))

-- A row computed as ω is a column expression independent of the row.
private
  column : ∀ {t : Table Γ} → R.Rising t → transpose t ≡ R.raise (diagonal t)
  column R.start = refl
  column (R.more r) = cong s (column r)

  rises : ∀ {t : Table Γ} → R.Rising t → R.level (diagonal t) ≡ omega
  rises R.start = refl
  rises (R.more {t} r) = R.inside (diagonal t) ∙ cong R.step (rises r)

unbounded : ∀ {t : Table Γ} → R.Reading t omega → bound t ≡ single omega
unbounded (R.grows {u} r p) =
  stable p ∙ (columns {t = u} (diagonal u) (fromEq (column r)) ∙ cong single (rises r))

-- Partial application specializes the level of the row, never the whole bound.
row : Term Γ nat → Table Γ → R.Level Γ
row i t = R.replay (C.cons i var) (R.level t)

freshRow : (i : Term Γ nat) (t : Table Γ) →
           R.level (R.assign (C.cons i var) t) ≡ row i t
freshRow i t = R.again (C.cons i var) t

-- Transpose puts i next to the let. Binding it keeps j in scope.
private
  selected : Term Γ nat → Table Γ → R.Index Γ
  selected i t = bind (R.raise i) (transpose t)

  readRow : (i : Term Γ nat) (t : Table Γ) → R.level (selected i t) ≡ row i t
  readRow i t = R.stable (chain (C.zeta (R.raise i) (transpose t)) (fromEq subst)) ∙ freshRow i t
    where
    subst : C.instantiate (transpose t) (R.raise i) ≡ R.assign (C.cons i var) t
    subst = C.AfterRename.fusion terms {υ = lift terms (C.cons i var)}
              (λ { here → refl ; (there here) → refl ; (there (there x)) → refl }) t

rowStable : ∀ {i k : Term Γ nat} {t u : Table Γ} → i ≈ k → t ≈ u → row i t ≡ row k u
rowStable {i = i} {k} {t} {u} p q =
  sym (readRow i t) ∙ (R.stable (C.letC (renameEq there p) (renameEq swap q)) ∙ readRow k u)

importRow : (σ : Map Term Γ Δ) (i : Term Γ nat) (t : Table Γ) →
            row (walk terms σ i) (assign σ t) ≡ R.replay σ (row i t)
importRow σ i t =
  sym (readRow (walk terms σ i) (assign σ t)) ∙
  (cong R.level moved ∙ (R.again σ (selected i t) ∙ cong (R.replay σ) (readRow i t)))
  where
  moved : selected (walk terms σ i) (assign σ t) ≡ R.assign σ (selected i t)
  moved rewrite transposeAssign σ t | C.shiftSub {B = nat} σ i = refl

independentRow : ∀ {t : Table Γ} i k → transpose t ≈ R.raise k → bound t ≡ single (row i t)
independentRow {t = t} i k p = columns {t = t} k p ∙ cong single (sym eq)
  where
  eq : row i t ≡ R.level k
  eq = sym (readRow i t) ∙ R.stable
    (chain (C.letC C.same p) (chain (C.zeta (R.raise i) (R.raise k)) (fromEq (R.drop k (R.raise i)))))

-- An experiment for two Nat products. The outer step sees only the inner level.
module Products where
  close : R.Level (More Γ) → Bound Γ
  close (finite k) = single (R.level k)
  close omega = single omega
  close (supNat t) = bound t

  sameBound : ∀ {t : Table Γ} {l} → R.Reading t l → close l ≡ bound t
  sameBound (R.constant k p) = sym (rows k p)
  sameBound p@(R.grows _ _) = sym (unbounded p)
  sameBound (R.retained u p) = sym (stable p)

  open import Agda.Builtin.Sigma using (Σ; _,_)

  -- A table for the proof, independent of how the inner type was written.
  witness : (l : R.Level Γ) → Σ (R.Index Γ) (λ t → R.Reading t l)
  witness (finite k) = R.raise k , R.constant k C.same
  witness omega = var here , R.grows R.start C.same
  witness (supNat t) = t , R.retained t C.same

  -- Substitute under the outer binder, or close it and replay the whole bound.
  specialize : (σ : Map Term Γ Δ) (l : R.Level (More Γ)) →
               close (R.replay (lift terms σ) l) ≡ replay σ (close l)
  specialize σ l with witness l
  ... | t , p rewrite sym (R.after (lift terms σ) p) | sameBound p =
    sameBound (R.read (assign σ t)) ∙ again σ t

  -- Introducing a fresh outer argument leaves an independent inner level alone.
  shift : Map Term Γ (More Γ)
  shift x = var (there x)

  private
    weakening : (k : Term Γ nat) → walk terms shift k ≡ R.raise k
    weakening k = sym (C.AfterRename.fusion terms {σ = var} {τ = there} {υ = shift} (λ _ → refl) k)
                  ∙ C.identitySub (λ _ → refl) (R.raise k)

    outside : (t : R.Index Γ) → transpose (R.assign shift t) ≡ R.raise t
    outside t = C.AfterSub.fusion names refl C.shiftRen {υ = shift}
                  (λ { here → refl ; (there x) → refl }) t ∙ weakening t

  independent : (l : R.Level Γ) → close (R.replay shift l) ≡ single (R.replay var l)
  independent l with witness l
  ... | t , p rewrite sym (R.after shift p) | sym (R.after var p) =
    sameBound (R.read (R.assign shift t)) ∙
    (columns {t = R.assign shift t} t (fromEq (outside t)) ∙
     cong (λ u → single (R.level u))
       (sym (C.identitySub {σ = lift terms var} (λ { here → refl ; (there x) → refl }) t)))

module Comparison where
  open import Agda.Builtin.Sigma using (Σ; _,_)
  open import FunctionConversion using (Empty)
  open import FunctionChecking using (Decide; yes; no)
  open import OpenNaturalConversion using (sameTerm; compareOpen)
  open import JointLevelComparison using (Pairing; search; mapDecision; module TwoBinders)
  open TwoBinders using (written; exchanged)

  order : Pairing 2 2 → Table Γ → Table Γ
  order written t = t
  order exchanged t = transpose t

  -- Compare computed bounds. RecursiveLevels.stable gives equal unary answers
  -- for convertible inputs. A raw joint body might still lose a binder.
  Matches : Bound Γ → Bound Γ → Set
  Matches (single a) (single b) = a ≡ b
  Matches (joint t) (joint u) = Σ (Pairing 2 2) (λ p → order p t ≈ u)
  Matches _ _ = Empty

  unary : (a b : R.Level Γ) → Decide (a ≡ b)
  unary (finite k) (finite l) = mapDecision (cong finite) (λ { refl → refl }) (sameTerm k l)
  unary (finite _) omega = no (λ ())
  unary (finite _) (supNat _) = no (λ ())
  unary omega (finite _) = no (λ ())
  unary omega omega = yes refl
  unary omega (supNat _) = no (λ ())
  unary (supNat _) (finite _) = no (λ ())
  unary (supNat _) omega = no (λ ())
  unary (supNat t) (supNat u) = mapDecision (cong supNat) (λ { refl → refl }) (sameTerm t u)

  compare : (a b : Bound Γ) → Decide (Matches a b)
  compare (single a) (single b) = unary a b
  compare (joint t) (joint u) = search 2 2 _ (λ p → compareOpen (order p t) u)
  compare (single _) (joint _) = no (λ ())
  compare (joint _) (single _) = no (λ ())

  private
    twice : (t : Table Γ) → transpose (transpose t) ≡ t
    twice {Γ} t = C.AfterRename.fusion names {υ = λ x → x} point t ∙ renameId t
      where
      point : ∀ {A} (x : Var (More (More Γ)) A) → swap (swap x) ≡ x
      point here = refl
      point (there here) = refl
      point (there (there x)) = refl

    reverseTest : (a b : R.Level (More Γ)) → drops a b ≡ drops b a
    reverseTest (finite k) b = sym (one b k)
    reverseTest omega (finite _) = refl
    reverseTest omega omega = refl
    reverseTest omega (supNat _) = refl
    reverseTest (supNat _) (finite _) = refl
    reverseTest (supNat _) omega = refl
    reverseTest (supNat _) (supNat _) = refl

    unchanged : (t : Table Γ) → unused (transpose t) ≡ unused t
    unchanged t rewrite twice t = reverseTest (R.level (transpose t)) (R.level t)

    normal : (t : Table Γ) → t ≈ nf t
    normal t with normalize t
    ... | result _ q = q

  readIndex : (a : R.Index Γ) {k : Term Γ nat} → single (R.level a) ≡ single (finite k) → a ≈ R.raise k
  readIndex a with R.level a | R.read a
  ... | _ | R.constant _ p = λ { refl → p }
  ... | _ | R.grows _ _ = λ ()
  ... | _ | R.retained _ _ = λ ()

  -- A finite bound for the table forces both coordinates out of its index.
  independent : (t : Table Γ) {k : Term Γ nat} →
                bound t ≡ single (finite k) → t ≈ R.raise (R.raise k)
  independent {Γ} t {k} with unused t in found
  ... | false = λ ()
  ... | true = λ eq → remove (omission t found) (readIndex (diagonal t) eq)
    where
    oneLeft : ∀ {u : Table Γ} a → u ≈ R.raise a → diagonal u ≈ R.raise k →
              u ≈ R.raise (R.raise k)
    oneLeft a p q = chain p (renameEq there
      (chain (C.flip (chain (renameEq together p) (fromEq (diagonalDrop a)))) q))

    remove : Omission t → diagonal t ≈ R.raise k → t ≈ R.raise (R.raise k)
    remove (noColumn a p) q = oneLeft a p q
    remove (noRow a p) q = chain (fromEq (sym (twice t)))
      (chain (renameEq swap (oneLeft a p (chain (fromEq (sameInput t)) q))) (fromEq (swapOuter k)))

  exchange : (t : Table Γ) → Matches (bound t) (bound (transpose t))
  exchange t rewrite unchanged t with unused t
  ... | true = cong R.level (sym (sameInput t))
  ... | false = exchanged , chain (renameEq swap (C.flip (normal t))) (normal (transpose t))

  same : (a : Bound Γ) → Matches a a
  same (single _) = refl
  same (joint _) = written , C.same

  -- A winning correspondence survives even when the answer ceases to be joint.
  preserve : (σ : Map Term Γ Δ) (a b : Bound Γ) →
             Matches a b → Matches (replay σ a) (replay σ b)
  preserve σ (single a) (single .a) refl = refl
  preserve σ (single _) (joint _) ()
  preserve σ (joint _) (single _) ()
  preserve σ (joint t) (joint u) (written , p)
    rewrite stable (R.transport (lift terms σ) p) = same (bound (assign σ u))
  preserve σ (joint t) (joint u) (exchanged , p)
    rewrite sym (stable (R.transport (lift terms σ) p)) | sym (transposeAssign σ t) =
    exchange (assign σ t)

  fresh : (σ : Map Term Γ Δ) (t u : Table Γ) → Matches (bound t) (bound u) →
          Matches (bound (assign σ t)) (bound (assign σ u))
  fresh σ t u m rewrite again σ t | again σ u = preserve σ (bound t) (bound u) m

module Meaning {Γ} (σ : Map Term Γ empty) where
  open import Agda.Builtin.Nat using (Nat)
  open import Agda.Builtin.Sigma using (_,_)
  open import JointLevelComparison using (module TwoBinders)
  open TwoBinders using (written; exchanged)
  open import FunctionConversion using (Both; both)
  open L using (fin; _⊑_)

  entry : Table Γ → Nat → Nat → Nat
  entry t i j = C.interpret (assign σ t) (C.put j (C.put i C.emptyD))

  private
    point : ∀ {t u} → t ≈ u → ∀ i j → entry t i j ≡ entry u i j
    point p i j = C.sound {ρ = C.put j (C.put i C.emptyD)} {θ = C.put j (C.put i C.emptyD)}
      (R.transport (lift terms σ) p) (λ { here → refl ; (there here) → refl ; (there (there ())) })

    exchange : ∀ t i j → entry t j i ≡ entry (transpose t) i j
    exchange t i j rewrite sym (transposeAssign σ t) =
      C.WalkModel.soundWalk names C.renameUnder {σ = swap}
        {ρ = C.put i (C.put j C.emptyD)} {θ = C.put j (C.put i C.emptyD)} (assign σ t)
        (λ { here → refl ; (there here) → refl ; (there (there ())) })
        (λ { here → refl ; (there here) → refl ; (there (there ())) })

  -- Pin the surviving coordinate before quantifying over all pairs.
  noColumnAt : ∀ {t k} → t ≈ R.raise k → ∀ i j → entry t i j ≡ R.value (R.assign σ k) i
  noColumnAt {k = k} p i j = point p i j ∙ sym raised
    where
    raised : R.value (R.assign σ k) i ≡ entry (R.raise k) i j
    raised rewrite C.shiftSub {B = nat} (lift terms σ) k =
      C.WalkModel.soundWalk names C.renameUnder {σ = there}
        {ρ = C.put i C.emptyD} {θ = C.put j (C.put i C.emptyD)} (R.assign σ k)
        (λ { here → refl ; (there here) → refl ; (there (there ())) })
        (λ { here → refl ; (there ()) })

  noRowAt : ∀ {t k} → transpose t ≈ R.raise k → ∀ i j → entry t i j ≡ R.value (R.assign σ k) j
  noRowAt {t} {k} p i j = exchange t j i ∙ noColumnAt {k = k} p j i

  module _ (b : L.Lv) where
    All : Table Γ → Set
    All t = ∀ i j → fin (entry t i j) ⊑ b

    Covers : Bound Γ → Set
    Covers (single (finite k)) = fin (C.answer (walk terms σ k)) ⊑ b
    Covers (single omega) = L.omega+ 0 ⊑ b
    Covers (single (supNat u)) = L.Bound (R.value (R.assign σ u)) b
    Covers (joint t) = All t

    private
      _⇔_ : Set → Set → Set
      P ⇔ Q = Both (P → Q) (Q → P)

      via : ∀ {P Q S} → P ⇔ Q → Q ⇔ S → P ⇔ S
      via (both f g) (both h k) = both (λ x → h (f x)) (λ x → g (k x))

      move : ∀ {x y} → x ≡ y → fin x ⊑ b → fin y ⊑ b
      move refl x = x

      least : ∀ {f l} → L.Supremum f l → L.Bound f b ⇔ (l ⊑ b)
      least p = both (L.Supremum.least p b) (λ q n → L.⊑-trans (L.Supremum.bounds p n) q)

      unary : ∀ k a → R.Correct σ k a → L.Bound (R.value (R.assign σ k)) b ⇔ Covers (single a)
      unary k (finite _) p = least p
      unary k omega p = least p
      unary k (supNat _) p = both (λ h n → move (R.same σ p n) (h n))
                                   (λ h n → move (sym (R.same σ p n)) (h n))

      reduced : ∀ t → Omission t → All t ⇔ Covers (bound t)
      reduced t (noColumn k p) rewrite rows k p =
        via (both (λ h i → move (noColumnAt {k = k} p i 0) (h i 0))
                  (λ h i j → move (sym (noColumnAt {k = k} p i j)) (h i)))
            (unary k (R.level k) (R.correct σ k))
      reduced t (noRow k p) rewrite columns {t = t} k p =
        via (both (λ h j → move (noRowAt {t} {k} p 0 j) (h 0 j))
                  (λ h i j → move (sym (noRowAt {t} {k} p i j)) (h j)))
            (unary k (R.level k) (R.correct σ k))

      equal : ∀ {t u} → t ≈ u → All t ⇔ All u
      equal p = both (λ h i j → move (point p i j) (h i j))
                     (λ h i j → move (sym (point p i j)) (h i j))

      retained : ∀ t → unused t ≡ false → All t ⇔ Covers (bound t)
      retained t p rewrite p with normalize t
      ... | result _ eq = equal eq

    correct : ∀ t → All t ⇔ Covers (bound t)
    correct t = check (unused t) refl
      where
      check : ∀ flag → unused t ≡ flag → All t ⇔ Covers (bound t)
      check true p = reduced t (omission t p)
      check false p = retained t p

    private
      atNumber : ∀ j n → R.value (R.assign σ (R.raise (C.numeral n))) j ≡ n
      atNumber j zero = refl
      atNumber j (suc n) = cong suc (atNumber j n)

      cell : ∀ t n j → entry t n j ≡ R.value (R.assign σ (selected (C.numeral n) t)) j
      cell t n j rewrite atNumber j n = exchange t j n

      each : ∀ t n → L.Bound (entry t n) b ⇔ Covers (single (row (C.numeral n) t))
      each t n rewrite sym (readRow (C.numeral n) t) =
        via (both (λ h j → move (cell t n j) (h j))
                  (λ h j → move (sym (cell t n j)) (h j)))
            (unary _ _ (R.correct σ (selected (C.numeral n) t)))

    open import FunctionChecking using (module Rules)

    -- Compare upper bounds without finding a least upper bound for each row.
    allRows : ∀ t → Covers (bound t) ⇔ (∀ n → Covers (single (row (C.numeral n) t)))
    allRows t with correct t
    ... | both fromAll toAll = both
      (λ p n → Rules.left (each t n) (toAll p n))
      (λ q → fromAll λ n → Rules.right (each t n) (q n))

    -- A candidate bounds the proposed product exactly when it bounds every
    -- specialization of the inner level, even if a row remains symbolic.
    allArguments : ∀ l → Covers (Products.close l) ⇔
      (∀ n → Covers (single (R.replay (C.cons (C.numeral n) var) l)))
    allArguments l with Products.witness l
    ... | t , p rewrite Products.sameBound p = via (allRows t)
      (both (λ h n → cast (sameRow n) (h n)) (λ h n → cast (sym (sameRow n)) (h n)))
      where
      sameRow : ∀ n → row (C.numeral n) t ≡ R.replay (C.cons (C.numeral n) var) l
      sameRow n = sym (freshRow (C.numeral n) t) ∙ R.after (C.cons (C.numeral n) var) p

      cast : ∀ {a c} → a ≡ c → Covers (single a) → Covers (single c)
      cast refl x = x

    agreement : ∀ a c → Comparison.Matches a c → Covers a ⇔ Covers c
    agreement (single _) (single _) refl = both (λ x → x) (λ x → x)
    agreement (single _) (joint _) ()
    agreement (joint _) (single _) ()
    agreement (joint _) (joint _) (written , p) = equal p
    agreement (joint t) (joint _) (exchanged , p) =
      via (both (λ h i j → move (exchange t i j) (h j i))
                (λ h i j → move (sym (exchange t j i)) (h j i))) (equal p)

module Examples where
  i : Table Γ
  i = var (there here)
  j : Table Γ
  j = var here

  F = extend empty (nat ⇒ nat ⇒ nat)
  source : Table F
  source = s (app (app (var (there (there here))) i) j)

  both : bound source ≡ joint source
  both = refl

  use : Table Γ → Bound Γ
  use t = replay (C.cons (lam (lam t)) (λ ())) (bound source)

  constant : use {empty} (C.numeral 7) ≡ single (finite (C.numeral 8))
  constant = refl

  -- An early guess of ω for the unknown function would survive this import.
  productAtSeven : replay (C.cons (lam (lam (C.numeral 7))) (λ ())) (Products.close (R.level source))
                   ≡ single {empty} (finite (C.numeral 8))
  productAtSeven = refl

  left : use {empty} i ≡ single omega
  left = refl

  right : use {empty} j ≡ single omega
  right = refl

  third : row (C.numeral 3) (s (i {empty})) ≡ finite (C.numeral 4)
  third = refl

  atEveryRow : row (C.numeral 3) (s (j {empty})) ≡ omega
  atEveryRow = refl

  -- Both bounds reduce to single omega, but at 3 the levels are 4 and omega.
  open import FunctionConversion using (Empty)

  noRowFromBound :
    ((t u : Table empty) → bound t ≡ bound u → row (C.numeral 3) t ≡ row (C.numeral 3) u) → Empty
  noRowFromBound infer with infer (s i) (s j) refl
  ... | ()

  -- The importer supplies f in both the first argument f 3 0 and the cell level.
  requested : R.Level F
  requested = row (app (app (var here) (C.numeral 3)) z) source

  firstProjection : R.replay (C.cons (lam (lam (i {empty}))) (λ ())) requested ≡ finite (C.numeral 4)
  firstProjection = refl

  secondProjection : R.replay (C.cons (lam (lam (j {empty}))) (λ ())) requested ≡ omega
  secondProjection = refl

  slow : use {empty} (R.slowZero i) ≡ single (supNat R.slow)
  slow = refl

  -- f 0 j = 0, f (S k) j = j.
  mixed : Table empty
  mixed = recN z (lam (lam (var (there (there here))))) i

  retained : use mixed ≡ joint (s mixed)
  retained = refl

  -- Both binders remain. The first row is finite and the second reaches ω.
  mixedProduct : Products.close (R.level (s mixed)) ≡ joint (s mixed)
  mixedProduct = refl

  first : row z (s mixed) ≡ finite (s z)
  first = refl

  second : row (s z) (s mixed) ≡ omega
  second = refl

  -- Equal inputs miss every large entry of the first row.
  sparse : Table empty
  sparse = s (recN j (lam (lam z)) i)

  diagonalOne : ∀ n → R.value (diagonal sparse) n ≡ 1
  diagonalOne zero = refl
  diagonalOne (suc n) = refl

  rowZero : ∀ n → C.interpret sparse (C.put n (C.put 0 C.emptyD)) ≡ suc n
  rowZero n = refl

  keepBoth : bound sparse ≡ joint sparse
  keepBoth = refl

  noFinite : ∀ m → Meaning.Covers (λ ()) (L.fin m) (bound sparse) → L.⊥
  noFinite m cover with cover 0 m
  ... | L.fin-fin p = L.tooLarge p

  H = extend empty (nat ⇒ nat)
  hj : Table H
  hj = app (var (there (there here))) j

  col : R.Index H
  col = s (app (var (there here)) (var here))

  oneColumn : use hj ≡ single (supNat col)
  oneColumn = refl

  -- An outer choice n decides which of the selectors survives.
  choice : Table (More H)
  choice = s (recN (app (var (there (there (there here)))) j)
                   (lam (lam (var (there (there (there here)))))) (var (there (there here))))

  choose : Term H nat → Bound H
  choose n = replay (C.cons n var) (bound choice)

  pending : bound choice ≡ joint choice
  pending = refl

  takeColumn : choose z ≡ single (supNat col)
  takeColumn = refl

  later : replay (C.cons (lam (C.numeral 7)) (λ ())) (choose z) ≡
          single {empty} (finite (C.numeral 8))
  later = refl

  takeRow : choose (s z) ≡ single omega
  takeRow = refl

  module Compare where
    open Comparison
    open import Agda.Builtin.Sigma using (_,_)
    open import FunctionChecking using (Decide; yes)
    open import JointLevelComparison using (module TwoBinders)
    open TwoBinders using (exchanged)
    open import OpenNaturalConversion using (accepts; compareOpen)

    -- Before closing the level, both variables refer to specific fields.
    fieldsDiffer : accepts (compareOpen source (transpose source)) ≡ false
    fieldsDiffer = refl

    usedSwap : Decide (Matches (joint source) (joint (transpose source))) → Bool
    usedSwap (yes (exchanged , _)) = true
    usedSwap _ = false

    needsExchange : usedSwap (compare (bound source) (bound (transpose source))) ≡ true
    needsExchange = refl

    shifted : Table F
    shifted = s (app (app (var (there (there here))) i) (s j))

    neither : accepts (compare (bound source) (bound shifted)) ≡ false
    neither = refl

    outer : Table (extend F (nat ⇒ nat ⇒ nat))
    outer = s (app (app (var (there (there (there here)))) i) j)

    inner : Table (extend F (nat ⇒ nat ⇒ nat))
    inner = s (app (app (var (there (there here))) i) j)

    keepOuterReferences : accepts (compare (bound outer) (bound inner)) ≡ false
    keepOuterReferences = refl

    specialize : Table H → Table F → Bound H
    specialize f t = replay (C.cons (lam (lam f)) (λ ())) (bound t)

    hi = transpose hj

    exchangedShrinks : specialize hi (transpose source) ≡ single (supNat col)
    exchangedShrinks = refl

    nowEqual : accepts (compare (specialize hi source) (specialize hi shifted)) ≡ true
    nowEqual = refl

    stillDifferent : accepts (compare (specialize hj source) (specialize hj shifted)) ≡ false
    stillDifferent = refl
