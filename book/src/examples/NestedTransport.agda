{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module NestedTransport where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (fst; snd; _,_)
open import RawTerms true
open import RawConversion true using (Path; stop; _then_; renStep; subStep; stay; _⇒_; confluent; meet; both;
  append; equal; step)
open import RawDefinitions true using (expand; expandShift; dropRaised; atVariables; renameAll)
open import RawExchange true using (renamed; unchanged; Converts; reduces; meet-up-to-order; via; across; invert)
open import DeclarationOrder using (module MapTerms; transport)
open import RawTyping true using (Context; param; local; env; Lookup; hereP; skipP; hereD; skipD;
  Renames; module Renames; liftP; liftD; weakenP; weakenD; module Renaming; module Substitution)
open import DeclarationCode using (Related; extend; index; module Rename; module Substitute)
open import DeclarationSteps using (singleCode)
open import CheckedCodes using (module Encoding)
open import NestedConversion using (Meets; join; push)
open import NestedApplications using (In; compose; reverse)
open import NestedTyping
open Encoding In

map : ∀ {R : Term → Term → Set} (f : Term → Term) →
      (∀ {t u} → R t u → R (f t) (f u)) → ∀ {t u} → Path R t u → Path R (f t) (f u)
map f h stop = stop
map f h (p then ps) = h p then map f h ps

rename : ∀ ρ {t u} → Meets t u → Meets (ren ρ t) (ren ρ u)
rename ρ (join a c p d b) =
  join (map (ren ρ) (renStep ρ) a) (Rename.term {ρ} refl c) (map (ren ρ) (renamed ρ) p)
       (Rename.term {ρ} refl d) (map (ren ρ) (renStep ρ) b)

replace : ∀ {σ τ t u} → Related σ τ → Meets t u → Meets (sub σ t) (sub σ u)
replace {σ} {τ} h (join a c p d b) =
  join (map (sub σ) (subStep σ σ (λ i → stay _)) a) (Substitute.term h c)
       (map (sub τ) (MapTerms.term {x = τ} {y = τ} (λ i → unchanged _)) p)
       (Substitute.term h d) (map (sub σ) (subStep σ σ (λ i → stay _)) b)

-- Moving a variable commutes with expansion, including when that
-- variable stands for the initializer of a transparent definition.
record Moves (Γ Δ : Context) (ρ : Ren) : Set where
  constructor moves
  field
    names′ : Renames Γ Δ ρ
    atName : ∀ i → expand (env Δ) (ρ i) ≡ ren ρ (expand (env Γ) i)
open Moves

moveTerm : ∀ {Γ Δ ρ} → Moves Γ Δ ρ → ∀ t →
           sub (expand (env Δ)) (ren ρ t) ≡ ren ρ (sub (expand (env Γ)) t)
moveTerm {Γ} {Δ} {ρ} m t =
  subRen (expand (env Δ)) ρ (λ i → ren ρ (expand (env Γ) i)) (atName m) t ∙
  sym (renSub ρ (expand (env Γ)) _ (λ _ → refl) t)

moveP : ∀ {Γ Δ ρ} A → Moves Γ Δ ρ → Moves (param Γ A) (param Δ (ren ρ A)) (liftR inner ρ)
names′ (moveP A m) = liftP A (names′ m)
atName (moveP A m) zero = refl
atName (moveP {Γ} {ρ = ρ} A m) (suc i) =
  cong (ren suc) (atName m i) ∙ sym (renWeaken ρ (expand (env Γ) i))

moveD : ∀ {Γ Δ ρ} A v → Moves Γ Δ ρ →
        Moves (local Γ A v) (local Δ (ren ρ A) (ren ρ v)) (liftR inner ρ)
names′ (moveD A v m) = liftD A v (names′ m)
atName (moveD {Γ} {ρ = ρ} A v m) zero =
  cong (ren suc) (moveTerm m v) ∙ sym (renWeaken ρ (sub (expand (env Γ)) v))
atName (moveD {Γ} {ρ = ρ} A v m) (suc i) = atName (moveP A m) (suc i)

moveEq : ∀ {Γ Δ ρ t u} → Moves Γ Δ ρ → In (env Γ) t u → In (env Δ) (ren ρ t) (ren ρ u)
moveEq {ρ = ρ} {t} {u} m p rewrite moveTerm m t | moveTerm m u = rename ρ p

open Renaming In Moves (λ m → Renames.position (names′ m)) moveP moveD
  (λ {t = t} {u} m → moveEq {t = t} {u} m) public

weakerP : ∀ {Γ A} → Moves Γ (param Γ A) suc
weakerP = moves weakenP (λ _ → refl)

weakerD : ∀ {Γ A v} → Moves Γ (local Γ A v) suc
weakerD = moves weakenD (λ _ → refl)

-- The intermediate terms of an untyped conversion can lack codes.
-- Move both paths to a common reduct, then transport its code by key.
alongConversion : ∀ {t u v} → Converts t u → Meets t v → Meets u v
alongConversion p h@(join a c _ _ _) with meet-up-to-order p
... | via l order r with confluent l a
...   | meet _ b d with across order b | push c d
...     | _ , both q perm | _ , both e _ with transport e perm
...       | _ , both f ord = compose (join (append r q) f (invert ord) e (append a d)) h

advance : ∀ {t u v} → t ⇒ u → Meets t v → Meets u v
advance p = alongConversion (reduces (step p))

-- The substitution after expansion may differ from the one on source
-- terms. Only its images need codes, including images beyond the context.
record Gives (Γ Δ : Context) (σ : Sub) : Set where
  field
    typed : ∀ {i A} → Lookup Γ i A → Δ ⊢ σ i ∶ sub σ A
    after : Sub
    codes : Sub
    proper : Related after codes
    atIndex : ∀ i → Converts (sub after (expand (env Γ) i)) (sub (expand (env Δ)) (σ i))
open Gives

commute : ∀ {Γ Δ σ} (m : Gives Γ Δ σ) t →
          Converts (sub (after m) (sub (expand (env Γ)) t)) (sub (expand (env Δ)) (sub σ t))
commute {Γ} {Δ} {σ} m t
  rewrite subSub (after m) (expand (env Γ)) (λ i → sub (after m) (expand (env Γ) i)) (λ _ → refl) t
        | subSub (expand (env Δ)) σ (λ i → sub (expand (env Δ)) (σ i)) (λ _ → refl) t =
    atVariables _ _ (atIndex m) t

raisedImage : ∀ σ v → sub (liftS inner σ) (ren suc v) ≡ ren suc (sub σ v)
raisedImage σ = expandShift σ (liftS inner σ) (λ _ → refl)

giveP : ∀ {Γ Δ σ} A → Gives Γ Δ σ → Gives (param Γ A) (param Δ (sub σ A)) (liftS inner σ)
typed (giveP {σ = σ} A m) hereP rewrite raisedImage σ A = variable′ hereP
typed (giveP {σ = σ} A m) (skipP {B = B} p)
  rewrite raisedImage σ B = renameTyped weakerP (typed m p)
after (giveP A m) = liftS inner (after m)
codes (giveP A m) = liftS inner (codes m)
proper (giveP A m) = extend inner (proper m)
atIndex (giveP A m) zero = reduces equal
atIndex (giveP {Γ} {Δ} {σ} A m) (suc i)
  rewrite raisedImage (after m) (expand (env Γ) i) | raisedImage (expand (env Δ)) (σ i) =
  renameAll suc (atIndex m i)

giveD : ∀ {Γ Δ σ} A v → Gives Γ Δ σ →
        Gives (local Γ A v) (local Δ (sub σ A) (sub σ v)) (liftS inner σ)
typed (giveD {σ = σ} A v m) hereD rewrite raisedImage σ A = variable′ hereD
typed (giveD {σ = σ} A v m) (skipD {B = B} p)
  rewrite raisedImage σ B = renameTyped weakerD (typed m p)
after (giveD A v m) = liftS inner (after m)
codes (giveD A v m) = liftS inner (codes m)
proper (giveD A v m) = extend inner (proper m)
atIndex (giveD {Γ} A v m) zero
  rewrite raisedImage (after m) (sub (expand (env Γ)) v) = renameAll suc (commute m v)
atIndex (giveD {Γ} {Δ} {σ} A v m) (suc i)
  rewrite raisedImage (after m) (expand (env Γ) i)
        | expandShift (expand (env Δ)) (expand (env (local Δ (sub σ A) (sub σ v)))) (λ _ → refl) (σ i) =
  renameAll suc (atIndex m i)

giveEq : ∀ {Γ Δ σ t u} → Gives Γ Δ σ → In (env Γ) t u → In (env Δ) (sub σ t) (sub σ u)
giveEq {t = t} {u} m p = reverse (alongConversion (commute m u)
  (reverse (alongConversion (commute m t) (replace (proper m) p))))

open Substitution In Gives typed (λ m _ → giveP _ m) (λ m _ _ → giveD _ _ m)
  (λ {t = t} {u} m _ _ → giveEq {t = t} {u} m) public

argument : ∀ {Γ A x} → Valid Γ → Γ ⊢ x ∶ A → Gives (param Γ A) Γ (single x)
typed (argument {A = A} {x} g t) hereP rewrite dropRaised x A = t
typed (argument {x = x} g t) (skipP {B = B} p) rewrite dropRaised x B = variable′ p
after (argument {Γ} {x = x} g t) = single (sub (expand (env Γ)) x)
codes (argument g t) = single (fst (expandedTerm g t))
proper (argument g t) = singleCode (snd (expandedTerm g t))
atIndex (argument g t) zero = reduces equal
atIndex (argument {Γ} {x = x} g t) (suc i)
  rewrite dropRaised (sub (expand (env Γ)) x) (expand (env Γ) i) = reduces equal

initializer : ∀ {Γ A v} → Valid Γ → Γ ⊢ v ∶ A → Gives (local Γ A v) Γ (single v)
typed (initializer {A = A} {v} g t) hereD rewrite dropRaised v A = t
typed (initializer {v = v} g t) (skipD {B = B} p) rewrite dropRaised v B = variable′ p
after (initializer g t) = after (argument g t)
codes (initializer g t) = codes (argument g t)
proper (initializer g t) = proper (argument g t)
atIndex (initializer {Γ} {v = v} g t) zero
  rewrite dropRaised (sub (expand (env Γ)) v) (sub (expand (env Γ)) v) = reduces equal
atIndex (initializer g t) (suc i) = atIndex (argument g t) (suc i)
