{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ArithmeticBinders where

open import Agda.Builtin.Bool using (true)
open import RawTerms true
open import RawConversion true using (U; step; zeta; stay)
open import RawTyping true using (Context; param; local; env; Lookup; hereP; hereD; skipP; skipD; module Substitution)
import RawDefinitions true as D
import FunctionTerms as F
import ArithmeticConversion as A
import ArithmeticFunctions as L
open import ArithmeticContexts using (below; module Closure)
open import ArithmeticScope using (Prefix; module With; placed)
open import ArithmeticSubstitution using (module Under)
import ArithmeticProducts as P
import ArithmeticTyping as Typing

module Using (Law : F.Term → F.Term → Set) (match : P.Fits Law) where
  open With Law
  open Closure (P.Rule Law) using (Via; exact; raised; node′; Rows; more; empty; chain; back)
  open Under Law using (Known; weakerP; weakerD; renameTyped; rename)
  module Products = P.Using Law match
  module Check = Typing.Using Law match

  -- Compare the two expansions of a term, including beneath later binders.
  Images : Nat → Sub → Sub → Set
  Images k σ τ = ∀ i → Via k (σ i) (τ i)

  lift : ∀ d {k σ τ} → Images k σ τ → Images (below d k) (liftS d σ) (liftS d τ)
  lift outer e = e
  lift inner e zero = exact refl
  lift inner e (suc i) = raised (e i)

  mutual
    expand : ∀ {k σ τ} → Images k σ τ → ∀ t → Via k (sub σ t) (sub τ t)
    expand e (var i) = e i
    expand e (node f ts) = node′ (fields e ts)

    fields : ∀ {k σ τ ds} → Images k σ τ → (ts : Fields ds) → Rows k (subFields σ ts) (subFields τ ts)
    fields e end = empty
    fields e (_▹_ {d} t ts) = more (expand (lift d e) t) (fields e ts)

  -- Variables keep their positions. Each still checks at its former type,
  -- and its old and new definitions have convertible expansions.
  record Change (Γ Δ : Context) (σ : Sub) : Set where
    constructor change
    field
      k : Nat
      source : Prefix k Γ
      target : Prefix k Δ
      same : ∀ i → σ i ≡ var i
      position : ∀ {i B} → Lookup Γ i B → Δ J.⊢ var i ∶ B
      definitions : Images k (D.expand (env Γ)) (D.expand (env Δ))

  private
    open Change

    variableAt : ∀ {Γ Δ σ} → Change Γ Δ σ → ∀ {i B} → Lookup Γ i B → Δ J.⊢ σ i ∶ sub σ B
    variableAt {σ = σ} m {i} {B} q rewrite same m i | subId σ (same m) B = position m q

    parameter : ∀ {Γ Δ σ} A → Change Γ Δ σ →
      Change (param Γ A) (param Δ (sub σ A)) (liftS inner σ)
    parameter {Γ} {Δ} {σ} A m rewrite subId σ (same m) A = change (suc (k m))
      (source m) (target m) (liftId inner σ (same m)) pos (lift inner (definitions m))
      where
        pos : ∀ {i B} → Lookup (param Γ A) i B → param Δ A J.⊢ var i ∶ B
        pos hereP = J.variable′ hereP
        pos (skipP q) = renameTyped (weakerP {k m} (target m)) (position m q)

    definition : ∀ {Γ Δ σ} A v → Change Γ Δ σ →
      Change (local Γ A v) (local Δ (sub σ A) (sub σ v)) (liftS inner σ)
    definition {Γ} {Δ} {σ} A v m rewrite subId σ (same m) A | subId σ (same m) v =
      change (suc (k m)) (source m) (target m) (liftId inner σ (same m)) pos defs
      where
        pos : ∀ {i B} → Lookup (local Γ A v) i B → local Δ A v J.⊢ var i ∶ B
        pos hereD = J.variable′ hereD
        pos (skipD q) = renameTyped (weakerD {k m} (target m)) (position m q)
        defs : Images (suc (k m)) (D.expand (D.define (env Γ) v)) (D.expand (D.define (env Δ) v))
        defs zero = raised (expand (definitions m) v)
        defs (suc i) = raised (definitions m i)

    transfer : ∀ {Γ Δ σ t u} → Change Γ Δ σ → Compare (env Γ) t u → Compare (env Δ) (sub σ t) (sub σ u)
    transfer {Γ} {Δ} {σ} {t} {u} m q rewrite subId σ (same m) t | subId σ (same m) u =
      Products.At.restore (k m) Δ (target m) {t} {u}
        (chain (back (expand (definitions m) t))
          (chain (Products.At.forward (k m) Γ (source m) q) (expand (definitions m) u)))

    module Map = Substitution Compare Change variableAt (λ m _ → parameter _ m)
      (λ m _ _ → definition _ _ m) (λ m _ _ → transfer m)

  retype : ∀ {Γ Δ t T} → Change Γ Δ var → Γ J.⊢ t ∶ T → Δ J.⊢ t ∶ T
  retype {Δ = Δ} {t} {T} m q = restore (Map.substitute m q)
    where
      restore : Δ J.⊢ sub var t ∶ sub var T → Δ J.⊢ t ∶ T
      restore p rewrite subId var (λ _ → refl) t | subId var (λ _ → refl) T = p

  retypeRow : ∀ {e Γ Δ ks R i} → Change Γ Δ var → J.Row e Γ ks R i → J.Row e Δ ks R i
  retypeRow {R = R} m h with Map.subRow m h
  ... | h′ rewrite subId var (λ _ → refl) R = h′

  -- Conversion compares raw terms. Check preservation separately.
  record Replacement (Γ : Context) (t u : Term) : Set where
    constructor replace
    field
      equation : Compare (env Γ) t u
      preserves : ∀ {T} → Γ J.⊢ t ∶ T → Γ J.⊢ u ∶ T
  open Replacement

  unchanged : ∀ {Γ t} → Replacement Γ t t
  unchanged = replace (ordinary (D.raw (D.equality refl))) (λ p → p)

  module In (n : Nat) (Γ : Context) (p : Prefix n Γ) (g : Known Γ) where
    module Here = Check.In n Γ p g
    module Base = Products.At n Γ p
    module C = A.Closure Law (env Γ) (placed n)

    reverse : ∀ {x y} → Compare (env Γ) x y → Compare (env Γ) y x
    reverse q = scoped n Γ p refl (C.reverse (recover n Γ p q))

    -- A variable of the new type can still be used at the old type.
    paramChange : ∀ {A B i} → Γ J.⊢ A ∶ U i → Compare (env Γ) A B →
      Change (param Γ A) (param Γ B) var
    paramChange {A} {B} a q = change (suc n) p p (λ _ → refl) pos (λ _ → exact refl)
      where
        pos : ∀ {i T} → Lookup (param Γ A) i T → param Γ B J.⊢ var i ∶ T
        pos hereP = J.convert (J.variable′ hereP) (renameTyped (weakerP {n} p) a)
          (rename {Γ} {param Γ B} (weakerP {n} p) (reverse q))
        pos (skipP h) = J.variable′ (skipP h)

    localChange : ∀ {A B v w i} → Γ J.⊢ A ∶ U i → Compare (env Γ) A B → Compare (env Γ) v w →
      Change (local Γ A v) (local Γ B w) var
    localChange {A} {B} {v} {w} a q r = change (suc n) p p (λ _ → refl) pos defs
      where
        pos : ∀ {i T} → Lookup (local Γ A v) i T → local Γ B w J.⊢ var i ∶ T
        pos hereD = J.convert (J.variable′ hereD) (renameTyped (weakerD {n} p) a)
          (rename {Γ} {local Γ B w} (weakerD {n} p) (reverse q))
        pos (skipD h) = J.variable′ (skipD h)
        defs : Images (suc n) (D.expand (D.define (env Γ) v)) (D.expand (D.define (env Γ) w))
        defs zero = raised (Base.forward r)
        defs (suc i) = exact refl

    module Function {A A′ B B′} (domain : Replacement Γ A A′)
        (result : Replacement (param Γ A) B B′) where
      module Inside = Products.At (suc n) (param Γ A) p

      checkProduct : Here.Preserves (Pi A B) (Pi A′ B′)
      checkProduct (J.product a b) = J.product (preserves domain a)
        (retype (paramChange a (equation domain)) (preserves result b))
      checkProduct (J.convert t c q) = J.convert (checkProduct t) c q

      product : Replacement Γ (Pi A B) (Pi A′ B′)
      equation product = Base.restore (node′
        (more (Base.forward (equation domain)) (more (Inside.forward (equation result)) empty)))
      preserves product = checkProduct

      checkLambda : ∀ {t u} → Replacement (param Γ A) t u →
        Here.Preserves (Lam A B t) (Lam A′ B′ u)
      checkLambda body (J.lambda a b t) =
        J.convert (J.lambda (preserves domain a) (retype m b′)
          (retype m (J.convert (preserves body t) b′ (equation result))))
          (J.product a b) (reverse (equation product))
        where
          b′ = preserves result b
          m = paramChange a (equation domain)
      checkLambda body (J.convert t c q) = J.convert (checkLambda body t) c q

      function : ∀ {t u} → Replacement (param Γ A) t u →
        Replacement Γ (Lam A B t) (Lam A′ B′ u)
      equation (function body) = Base.restore (node′ (more (Base.forward (equation domain))
        (more (Inside.forward (equation result)) (more (Inside.forward (equation body)) empty))))
      preserves (function body) = checkLambda body

    application : ∀ {f f′ x y} → Replacement Γ f f′ → Replacement Γ x y →
      Replacement Γ (App f x) (App f′ y)
    equation (application f x) = scoped n Γ p refl
      (C.app (recover n Γ p (equation f)) (recover n Γ p (equation x)))
    preserves (application f x) t = Here.argStep (equation x) (preserves x) (Here.headStep (preserves f) t)

    unfold : ∀ {A v i} → Γ J.⊢ A ∶ U i → Γ J.⊢ v ∶ A →
      Replacement (local Γ A v) (var 0) (ren suc v)
    equation (unfold a x) = ordinary (D.unfold D.newest)
    preserves (unfold {A} {v} a x) = Check.In.atType (suc n) (local Γ A v) p
      (Under.extend Law {n} p g a) (J.variable′ hereD)
      (renameTyped (weakerD {n} p) x)

    module Binding {A A′ v w t u} (annotation : Replacement Γ A A′) (value : Replacement Γ v w)
        (body : Replacement (local Γ A v) t u) where

      checkLet : Here.Preserves (Let A v t) (Let A′ w u)
      checkLet q@(J.let′ {B = B} a x h) =
        J.convert (J.let′ a′ (J.convert (preserves value x) a′ (equation annotation))
          (retype (localChange a (equation annotation) (equation value)) (preserves body h)))
          (J.Formed.formation (Here.result q))
          (scoped n Γ p refl (C.reverse (Base.fill B (recover n Γ p (equation value)))))
        where a′ = preserves annotation a
      checkLet (J.convert q c e) = J.convert (checkLet q) c e

      -- The body may use the equation for the local name. Discharge that
      -- definition before comparing the two expressions in the outer scope.
      private
        inline : ∀ A v t → C.Compare (env Γ) (Let A v t) (t [ v ])
        inline A v t = C.ordinary (D.raw (step (zeta (stay v) (stay t))))

        atOld : Compare (env Γ) (t [ v ]) (u [ v ])
        atOld = move (suc n) n (local Γ A v) Γ (single v) p p (D.discharge v)
          (λ _ → refl) (equation body)

      binding : Replacement Γ (Let A v t) (Let A′ w u)
      equation binding = scoped n Γ p refl (C.trans (inline A v t)
        (C.trans (recover n Γ p atOld) (C.trans (Base.fill u (recover n Γ p (equation value)))
          (C.reverse (inline A′ w u)))))
      preserves binding = checkLet

open Using A.Equation P.roots public
module Extended = Using L.Law P.Functions.pairs
