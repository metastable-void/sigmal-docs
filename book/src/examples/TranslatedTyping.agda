{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module TranslatedTyping where

open import FunctionTerms
open import FunctionConversion using (U; Path; stop; _then_; Join; meet)
open import LocalDefinitions using (Env; expand; assume; define; asRenaming; expandShift; expandDischarged; dropRaised; unfold; pastVar; newest)
open import FiniteTranslation using (Bare; encode; renEncode; encodeSingle; guard)
open import FunctionTarget using (Backwards; Beta; beta; piDomain; piBody; lamDomain; lamBody; operator; operand)
open import FunctionTyping using
  (Context; nil; param; Lookup; hereP; skipP; maxN; Renames; liftP; weakenP)
import FunctionTyping as S
open import ContextNormalization using (translate; letBody; conversionPreserved; fromTarget)
open import FunctionNormalization using (Terminates; FiniteTermination)
open import WellFounded using (Acc)
open import Agda.Builtin.Sigma using (Σ; _,_; snd)

-- Target universes start at 1. Both the equality and the typing rules use target beta.
Sort : Nat → Term
Sort i = U (suc i)

infix 3 _⊩_∶_
data _⊩_∶_ (Γ : Context) : Term → Term → Set where
  variable′ : ∀ {i A} → Lookup Γ i A → Γ ⊩ var i ∶ A
  universe′ : ∀ i → Γ ⊩ Sort i ∶ Sort (suc i)
  product : ∀ {A B i j} → Γ ⊩ A ∶ Sort i → param Γ A ⊩ B ∶ Sort j →
            Γ ⊩ Pi A B ∶ Sort (maxN i j)
  lambda : ∀ {A B t i j} → Γ ⊩ A ∶ Sort i → param Γ A ⊩ B ∶ Sort j →
           param Γ A ⊩ t ∶ B → Γ ⊩ Bare A t ∶ Pi A B
  apply′ : ∀ {f a A B} → Γ ⊩ f ∶ Pi A B → Γ ⊩ a ∶ A → Γ ⊩ App f a ∶ (B [ a ])
  convert : ∀ {t A B j} → Γ ⊩ t ∶ A → Γ ⊩ B ∶ Sort j → Join (Path Beta) A B → Γ ⊩ t ∶ B

data Valid : Context → Set where
  nil✓ : Valid nil
  param✓ : ∀ {Γ A i} → Valid Γ → Γ ⊩ A ∶ Sort i → Valid (param Γ A)

betaSub : ∀ σ {t u} → Beta t u → Beta (sub σ t) (sub σ u)
betaSub σ (beta {t = t} {a}) rewrite subSingle σ t a = beta
betaSub σ (piDomain p) = piDomain (betaSub σ p)
betaSub σ (piBody p) = piBody (betaSub (liftS inner σ) p)
betaSub σ (lamDomain p) = lamDomain (betaSub σ p)
betaSub σ (lamBody p) = lamBody (betaSub (liftS inner σ) p)
betaSub σ (operator p) = operator (betaSub σ p)
betaSub σ (operand p) = operand (betaSub σ p)

mapPath : ∀ (f : Term → Term) → (∀ {t u} → Beta t u → Beta (f t) (f u)) →
          ∀ {t u} → Path Beta t u → Path Beta (f t) (f u)
mapPath f lift stop = stop
mapPath f lift (p then ps) = lift p then mapPath f lift ps

subJoin : ∀ σ {a b} → Join (Path Beta) a b → Join (Path Beta) (sub σ a) (sub σ b)
subJoin σ (meet t a b) = meet (sub σ t) (mapPath (sub σ) (betaSub σ) a) (mapPath (sub σ) (betaSub σ) b)

renJoin : ∀ ρ {a b} → Join (Path Beta) a b → Join (Path Beta) (ren ρ a) (ren ρ b)
renJoin ρ {a} {b} p rewrite sym (asRenaming ρ a) | sym (asRenaming ρ b) =
  subJoin (λ i → var (ρ i)) p

rename : ∀ {Γ Δ ρ t A} → Renames Γ Δ ρ → Γ ⊩ t ∶ A → Δ ⊩ ren ρ t ∶ ren ρ A
rename m (variable′ p) = variable′ (S.Renames.position m p)
rename m (universe′ i) = universe′ i
rename m (product a b) = product (rename m a) (rename (liftP _ m) b)
rename m (lambda a b t) = lambda (rename m a) (rename (liftP _ m) b) (rename (liftP _ m) t)
rename {ρ = ρ} m (apply′ {a = a} {B = B} f x) rewrite renSingle ρ B a = apply′ (rename m f) (rename m x)
rename {ρ = ρ} m (convert t b p) = convert (rename m t) (rename m b) (renJoin ρ p)

Assigns : Context → Context → Sub → Set
Assigns Γ Δ σ = ∀ {i A} → Lookup Γ i A → Δ ⊩ σ i ∶ sub σ A

under : ∀ {Γ Δ} σ A → Assigns Γ Δ σ → Assigns (param Γ A) (param Δ (sub σ A)) (liftS inner σ)
under σ A m hereP rewrite expandShift σ (liftS inner σ) (λ i → refl) A = variable′ hereP
under σ A m (skipP {B = B} p) rewrite expandShift σ (liftS inner σ) (λ i → refl) B = rename weakenP (m p)

substitute : ∀ {Γ Δ t A} σ → Assigns Γ Δ σ → Γ ⊩ t ∶ A → Δ ⊩ sub σ t ∶ sub σ A
substitute σ m (variable′ p) = m p
substitute σ m (universe′ i) = universe′ i
substitute σ m (product a b) = product (substitute σ m a) (substitute (liftS inner σ) (under σ _ m) b)
substitute σ m (lambda a b t) =
  lambda (substitute σ m a) (substitute (liftS inner σ) (under σ _ m) b)
                            (substitute (liftS inner σ) (under σ _ m) t)
substitute σ m (apply′ {a = a} {B = B} f x) rewrite subSingle σ B a = apply′ (substitute σ m f) (substitute σ m x)
substitute σ m (convert t b p) = convert (substitute σ m t) (substitute σ m b) (subJoin σ p)

argument : ∀ {Γ a A} → Γ ⊩ a ∶ A → Assigns (param Γ A) Γ (single a)
argument {a = a} {A} x hereP rewrite dropRaised a A = x
argument {a = a} x (skipP {B = B} p) rewrite dropRaised a B = variable′ p

Formed : Context → Term → Set
Formed Γ A = Σ Nat (λ i → Γ ⊩ A ∶ Sort i)

lookupFormed : ∀ {Γ i A} → Valid Γ → Lookup Γ i A → Formed Γ A
lookupFormed (param✓ g a) hereP = _ , rename weakenP a
lookupFormed (param✓ g a) (skipP p) with lookupFormed g p
... | _ , b = _ , rename weakenP b

codomainFormed : ∀ {Γ A B T} → Γ ⊩ Pi A B ∶ T → Formed (param Γ A) B
codomainFormed (product _ b) = _ , b
codomainFormed (convert p _ _) = codomainFormed p

regular : ∀ {Γ t T} → Valid Γ → Γ ⊩ t ∶ T → Formed Γ T
regular g (variable′ p) = lookupFormed g p
regular g (universe′ i) = _ , universe′ (suc i)
regular g (product {i = i} {j} a b) = _ , universe′ (maxN i j)
regular g (lambda a b t) = _ , product a b
regular g (apply′ {a = a} f x) with regular g f
... | _ , prod with codomainFormed prod
...   | _ , cod = _ , substitute (single a) (argument x) cod
regular g (convert t b p) = _ , b

-- Every source entry keeps its de Bruijn position. A definition also has
-- a target assumption here, although every use translates to its initializer.
inContext : Context → Term → Term
inContext Γ = translate (S.env Γ)

targetContext : Context → Context
targetContext nil = nil
targetContext (param Γ A) = param (targetContext Γ) (inContext Γ A)
targetContext (S.local Γ A v) = param (targetContext Γ) (inContext Γ A)

record Environment (Γ : Context) : Set where
  field
    valid : Valid (targetContext Γ)
    lookup : ∀ {i A} → Lookup Γ i A → targetContext Γ ⊩ inContext Γ (var i) ∶ inContext Γ A
open Environment

emptyEnvironment : Environment nil
valid emptyEnvironment = nil✓
lookup emptyEnvironment ()

shift : ∀ e e′ → (∀ i → expand e′ (suc i) ≡ ren suc (expand e i)) → ∀ t →
        translate e′ (ren suc t) ≡ ren suc (translate e t)
shift e e′ law t = cong encode (expandShift (expand e) (expand e′) law t) ∙ renEncode suc (sub (expand e) t)

underParam : ∀ {Γ A i} → Environment Γ → targetContext Γ ⊩ inContext Γ A ∶ Sort i → Environment (param Γ A)
valid (underParam c a) = param✓ (valid c) a
lookup (underParam {Γ} {A} c a) hereP
  rewrite shift (S.env Γ) (assume (S.env Γ)) (λ _ → refl) A = variable′ hereP
lookup (underParam {Γ} c a) (skipP {i = i} {B} p)
  rewrite shift (S.env Γ) (assume (S.env Γ)) (λ _ → refl) B | renEncode suc (expand (S.env Γ) i) =
  rename weakenP (lookup c p)

underLocal : ∀ {Γ A v i} → Environment Γ → targetContext Γ ⊩ inContext Γ A ∶ Sort i →
             targetContext Γ ⊩ inContext Γ v ∶ inContext Γ A → Environment (S.local Γ A v)
valid (underLocal c a x) = param✓ (valid c) a
lookup (underLocal {Γ} {A} {v} c a x) S.hereD
  rewrite shift (S.env Γ) (define (S.env Γ) v) (λ _ → refl) A | renEncode suc (sub (expand (S.env Γ)) v) =
  rename weakenP x
lookup (underLocal {Γ} {v = v} c a x) (S.skipD {i = i} {B} p)
  rewrite shift (S.env Γ) (define (S.env Γ) v) (λ _ → refl) B | renEncode suc (expand (S.env Γ) i) =
  rename weakenP (lookup c p)

adjust : ∀ {Γ t u A B} → t ≡ u → A ≡ B → Γ ⊩ t ∶ A → Γ ⊩ u ∶ B
adjust refl refl p = p

guardTyped : ∀ {Γ B t i} → Γ ⊩ B ∶ Sort i → Γ ⊩ t ∶ B → Γ ⊩ guard B t ∶ B
guardTyped {B = B} {t} b x = adjust refl (dropRaised t B)
  (apply′ (lambda b (rename weakenP b) (variable′ hereP)) x)

callResult : ∀ e B a → translate e (B [ a ]) ≡ (translate (assume e) B [ translate e a ])
callResult e B a = cong encode (subSingle (expand e) B a) ∙
                   encodeSingle (sub (expand (assume e)) B) (sub (expand e) a)

localResult : ∀ e B v → (translate (define e v) B [ translate e v ]) ≡ translate e (B [ v ])
localResult e B v = cong (λ b → b [ translate e v ])
  (cong encode (sym (expandDischarged e v B)) ∙ renEncode suc (sub (expand e) (B [ v ]))) ∙
  dropRaised (translate e v) (translate e (B [ v ]))

preservesTyping : ∀ {Γ t T} → Environment Γ → Γ S.⊢ t ∶ T →
                  targetContext Γ ⊩ inContext Γ t ∶ inContext Γ T
preservesTyping c (S.variable′ p) = lookup c p
preservesTyping c (S.universe′ i) = universe′ i
preservesTyping c (S.product a b) = product a′ (preservesTyping (underParam c a′) b)
  where a′ = preservesTyping c a
preservesTyping c (S.lambda a b t) =
  lambda a′ b′ (guardTyped b′ (preservesTyping extended t))
  where
    a′ = preservesTyping c a
    extended = underParam c a′
    b′ = preservesTyping extended b
preservesTyping {Γ} c (S.apply′ {B = B} {a = a} f x) = adjust refl (sym (callResult (S.env Γ) B a))
  (apply′ (preservesTyping c f) (preservesTyping c x))
preservesTyping {Γ} c (S.let′ {A} {v} {t} {B} a x body) =
  adjust (sym (letBody (S.env Γ) A v t)) (localResult (S.env Γ) B v)
    (apply′ (lambda a′ bodySort body′) x′)
  where
    a′ = preservesTyping c a
    x′ = preservesTyping c x
    extended = underLocal c a′ x′
    body′ = preservesTyping extended body
    bodySort = snd (regular (valid extended) body′)
preservesTyping c (S.convert p b eq) =
  convert (preservesTyping c p) (preservesTyping c b) (conversionPreserved eq)

environment : ∀ {Γ} → S.Valid Γ → Environment Γ
environment S.nil✓ = emptyEnvironment
environment (S.param✓ g a) = underParam c (preservesTyping c a)
  where c = environment g
environment (S.local✓ g a x) = underLocal c (preservesTyping c a) (preservesTyping c x)
  where c = environment g

TargetNormalization : Set
TargetNormalization = ∀ {Γ t T} → Valid Γ → Γ ⊩ t ∶ T → Acc (Backwards Beta) t

sourceNormalization : TargetNormalization → ∀ {Γ t T} → S.Valid Γ → Γ S.⊢ t ∶ T → Terminates (S.env Γ) t
sourceNormalization theorem {Γ} {t} g p = fromTarget (S.env Γ) t (theorem (valid c) (preservesTyping c p))
  where c = environment g

finiteNormalization : TargetNormalization → FiniteTermination
finiteNormalization theorem = sourceNormalization theorem

-- A : U 0, T = A. Inside the lambda, the body has type T and the annotation says A.
module AliasExample where
  Γ = param nil (U 0)
  alias = Let (U 0) (var 0) (Lam (var 0) (var 2) (var 0))
  source : Γ S.⊢ alias ∶ Pi (var 0) (var 1)
  source = S.let′ (S.universe′ 0) (S.variable′ hereP)
    (S.lambda (S.variable′ S.hereD) outerA (S.convert (S.variable′ hereP) outerA (unfold (pastVar newest))))
    where
      outerA : param (S.local Γ (U 0) (var 0)) (var 0) S.⊢ var 2 ∶ U 0
      outerA = S.variable′ (skipP (S.skipD hereP))

  -- The binder introduced for T is absent from the target body.
  result : param nil (U 1) ⊩
           App (Bare (U 1) (Bare (var 1) (guard (var 2) (var 0)))) (var 0) ∶ Pi (var 0) (var 1)
  result = preservesTyping (environment (S.param✓ S.nil✓ (S.universe′ 0))) source
