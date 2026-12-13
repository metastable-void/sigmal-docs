{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordCorrespondence where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawTerms true
open import RawConversion true using (U; Both; both; Empty; Absent; Select; first; skip; pick; equal; step; projectβ; stayFields)
open import RawDefinitions true
open import RawTyping true
open import RawProjection true using (projectionβ)
open import RawPreservation true using (follow; retarget; instantiateEq)
open import RawEquality true using (yes; no)
open import ProjectionInference using (find)
open import RecordConversion using (absent)
open import LiteralInputs using (inputs)
import RecordReduction as Copy

-- Compare at one fresh receiver. Neither lookup claims that it has both types.
At : Term → Nat → Term → Set
At R k A = Field on (var 0) k (ren suc R) A

Maps : Env → Term → Term → Set
Maps E R S = ∀ {k A} → At R k A → Σ Term (λ B → Both (At S k B) (In (assume E) A B))

compose : ∀ {E R S T} → Maps E R S → Maps E S T → Maps E R T
compose p q f with p f
... | _ , both g a with q g
...   | _ , both h b = _ , both h (trans a b)

fixed : ∀ {Γ ks R S i} → Row on Γ ks S i → In (env Γ) R S → Maps (env Γ) R S
fixed {Γ} {S = S} h eq f =
  follow f g (get′ g (variable′ hereP)) (renameIn suc (λ p → unfold (pastVar p)) eq) (raw equal)
  where
    g : Row on (param Γ S) _ (ren suc S) _
    g = renameRow weakenP h

-- A substitution can change a field type but cannot create a new field.
original : ∀ {Γ ks R i x k A} σ → Row on Γ ks R i →
           (∀ {j B} → Field on x j R B → Γ ⊢ Get on j x ∶ B) →
           Field on (sub σ x) k (sub σ R) A →
           Σ Term (λ T → Both (Field on x k R T) (A ≡ sub σ T))
original σ (column _ _ _) typed head = _ , both head refl
original {x = x} {k} {A} σ (column {j} {B = D} _ _ d) typed (next f)
  with original σ (subRow (argument (typed head)) d) (λ g → typed (next g)) (align f)
  where
    align : Field on (sub σ x) k (sub (liftS inner σ) D [ Get on j (sub σ x) ]) A →
            Field on (sub σ x) k (sub σ (D [ Get on j x ])) A
    align p rewrite subSingle σ D (Get on j x) = p
... | _ , both h eq = _ , both (next h) eq

instantiate : ∀ {Γ ks R S i E k A} (σ : Sub) → Respects (assume (env Γ)) E σ →
              Row on Γ ks R i → Maps (env Γ) R S →
              Field on (σ 0) k (sub σ (ren suc R)) A →
              Σ Term (λ B → Both (Field on (σ 0) k (sub σ (ren suc S)) B) (In E A B))
instantiate {Γ} {ks} {R} {S} {i} σ respects h p f
  with original σ g (get′ g (variable′ hereP)) f
  where
    g : Row on (param Γ R) ks (ren suc R) i
    g = renameRow weakenP h
... | _ , both a refl with p a
...   | _ , both b eq = _ , both (subField σ b) (substIn σ respects eq)

atReceiver : ∀ {Γ ks R S i r k A} → Row on Γ ks R i → Maps (env Γ) R S → Field on r k R A →
             Σ Term (λ B → Both (Field on r k S B) (In (env Γ) A B))
atReceiver {R = R} {S} {r = r} {k} {A} h p with instantiate {S = S} {k = k} {A = A} (single r) (supply _) h p
... | f rewrite dropRaised r R | dropRaised r S = f

-- Keep the receiver fresh when substituting for outer variables.
specialize : ∀ {Γ ks R S i E} (σ : Sub) → Respects (env Γ) E σ →
             Row on Γ ks R i → Maps (env Γ) R S → Maps E (sub σ R) (sub σ S)
specialize {R = R} {S} σ respects h p {k} {A}
  with instantiate {S = S} {k = k} {A = A} (liftS inner σ) (underAssumption σ respects) h p
... | f rewrite expandShift σ (liftS inner σ) (λ _ → refl) R
              | expandShift σ (liftS inner σ) (λ _ → refl) S = f

includes : ∀ {Γ ks ls R S i j E} → Row on Γ ks R i → Row on Γ ls S j → Maps E R S → Covers ls ks
includes {Γ} {ks} {ls} {R} {S} h g p {k} a with absent k ks
... | yes n = n
... | no n with find (var 0) k ks h′ (get′ h′ (variable′ hereP)) n
  where
    h′ : Row on (param Γ R) ks (ren suc R) _
    h′ = renameRow weakenP h
...   | _ , f with p f
...     | _ , both b _ with absentField g′ (get′ g′ (variable′ hereP)) b a
  where
    g′ : Row on (param Γ S) ls (ren suc S) _
    g′ = renameRow weakenP g
...       | ()

-- Walk the target in its own order. Projection gives the actual initializer,
-- then the remaining declarations may use it in place of the projection.
rebuild : ∀ {Γ js xs ks R i T} → Row on Γ ks R i →
          (∀ {k A m} → Γ ⊢ A ∶ U m → Field on (Rec on js T xs) k R A →
                       Γ ⊢ Get on k (Rec on js T xs) ∶ A) →
          Entries on Γ js xs R
rebuild emptyRow typed = complete
rebuild {xs = xs} (column {B = B} _ a d) typed with typed a head
... | t with projectionβ t
...   | q , v = value q v (retarget
  (rebuild (subRow (argument t) d) (λ b f → typed b (next f)))
  (subRow (argument v) d) (instantiateEq B (raw (step (projectβ q (stayFields xs))))))

projectAt : ∀ {Γ ks ls R S i j r k A m} → Row on Γ ks R i → Row on Γ ls S j →
            Maps (env Γ) S R → Γ ⊢ r ∶ R → Γ ⊢ A ∶ U m → Field on r k S A →
            Γ ⊢ Get on k r ∶ A
projectAt h g p r a f with atReceiver g p f
... | _ , both b eq = convert (get′ h r b) a (reverse eq)

-- The embedding selects positions in the complete literal while the row shrinks.
copies : ∀ {Γ js ks S i r} → Row on Γ ks S i →
         (∀ {k A m} → Γ ⊢ A ∶ U m → Field on r k S A → Γ ⊢ Get on k r ∶ A) →
         (∀ {k} → Select k ks → Select k js) → Entries on Γ js (Copy.copies js r) S
copies emptyRow typed pos = complete
copies {Γ} {js} {r = r} (column {k} {A = A} {B} n a d) typed pos =
  insert q t (copies (subRow (argument t) d) (λ b f → typed b (next f))
                     (λ v → pos (skip (Copy.later-key n v) v))) (Copy.at-key q r)
  where
    q = pos (first refl n)
    t = typed a head
    insert : (p : Select k js) → ∀ {v} → Γ ⊢ v ∶ A →
             Entries on Γ js (Copy.copies js r) (B [ v ]) → pick p (Copy.copies js r) ≡ v →
             Entries on Γ js (Copy.copies js r) (RCons on k A B)
    insert p x ys refl = value p x ys

copy : ∀ {Γ ks ls R S i j r} → Row on Γ ks R i → Row on Γ ls S j →
       Maps (env Γ) S R → Γ ⊢ r ∶ R → Γ ⊢ Copy.rebuild ls S r ∶ S
copy h g p r = literal′ g (table′ g) (raw equal) (λ a → a)
  (copies g (projectAt h g p r) (λ q → q))

annotation : ∀ {Γ js T xs R} → Γ ⊢ Rec on js T xs ∶ R → In (env Γ) T R
annotation (convert r _ eq) = trans (annotation r) eq
annotation (literal′ _ _ _ _ _) = raw equal

-- Both directions matter. Mapping only the target fields to the source
-- would leave extra entries unchecked.
changeAnnotation : ∀ {Γ ks ls R S i j js xs T} → Row on Γ ks R i → Row on Γ ls S j →
                   Maps (env Γ) R S → Maps (env Γ) S R →
                   Γ ⊢ Rec on js T xs ∶ R → Γ ⊢ Rec on js S xs ∶ S
changeAnnotation h g p q r with inputs h (annotation r) r
... | both c _ = literal′ g (table′ g) (raw equal) (λ a → c (includes h g p a)) (rebuild g (projectAt h g q r))
