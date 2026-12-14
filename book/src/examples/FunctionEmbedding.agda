{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module FunctionEmbedding where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import FunctionTerms
open import FunctionConversion
open import FunctionTyping
open import LocalDefinitions using (expand; In; expanded; fromExpanded)
open import TargetEmbedding using (embed; shift; replace; instantiate)
import RawTerms true as T
import RawConversion true as C
import RawExchange true as X
import RawDefinitions true as D
import RawTyping true as R

parallelStep : ∀ {t u} → t ⇒ u → embed t C.⇒ embed u
parallelStep atom = C.atom
parallelStep (keep {universe _} done) = C.keep C.done
parallelStep (keep {constant _} done) = C.keep C.done
parallelStep (keep {pi} (a ▸ b ▸ done)) = C.keep (parallelStep a C.▸ parallelStep b C.▸ C.done)
parallelStep (keep {lam} (a ▸ b ▸ t ▸ done)) =
  C.keep (parallelStep a C.▸ parallelStep b C.▸ parallelStep t C.▸ C.done)
parallelStep (keep {app} (f ▸ a ▸ done)) = C.keep (parallelStep f C.▸ parallelStep a C.▸ C.done)
parallelStep (keep {def} (a ▸ v ▸ t ▸ done)) =
  C.keep (parallelStep a C.▸ parallelStep v C.▸ parallelStep t C.▸ C.done)
parallelStep (beta {t′ = t} {a′ = a} p q) rewrite instantiate t a = C.beta (parallelStep p) (parallelStep q)
parallelStep (zeta {v′ = v} {t′ = t} p q) rewrite instantiate t v = C.zeta (parallelStep p) (parallelStep q)

convertible : ∀ {t u} → t ≈ u → embed t C.≈ embed u
convertible equal = C.equal
convertible (step p) = C.step (parallelStep p)
convertible (back p) = C.back (convertible p)
convertible (chain p q) = C.chain (convertible p) (convertible q)

context : Context → R.Context
context nil = R.nil
context (param Γ A) = R.param (context Γ) (embed A)
context (local Γ A v) = R.local (context Γ) (embed A) (embed v)

-- A local definition expands in the context preceding it.
entry : ∀ Γ i → embed (expand (env Γ) i) ≡ D.expand (R.env (context Γ)) i
entry nil i = refl
entry (param Γ A) zero = refl
entry (param Γ A) (suc i) = shift (expand (env Γ) i) ∙ cong (T.ren suc) (entry Γ i)
entry (local Γ A v) zero =
  shift (sub (expand (env Γ)) v) ∙ cong (T.ren suc) (replace _ _ (entry Γ) v)
entry (local Γ A v) (suc i) = shift (expand (env Γ) i) ∙ cong (T.ren suc) (entry Γ i)

conversion : ∀ Γ {t u} → In (env Γ) t u → D.In (R.env (context Γ)) (embed t) (embed u)
conversion Γ {t} {u} p with convertible (expanded p)
... | q rewrite replace _ _ (entry Γ) t | replace _ _ (entry Γ) u = D.fromFull (X.reduces q)

look : ∀ {Γ i A} → Lookup Γ i A → R.Lookup (context Γ) i (embed A)
look (hereP {A = A}) rewrite shift A = R.hereP
look (hereD {A = A}) rewrite shift A = R.hereD
look (skipP {B = B} p) rewrite shift B = R.skipP (look p)
look (skipD {B = B} p) rewrite shift B = R.skipD (look p)

typed : ∀ {Γ t A} → Γ ⊢ t ∶ A → context Γ R.⊢ embed t ∶ embed A
typed (variable′ p) = R.variable′ (look p)
typed (universe′ i) = R.universe′ i
typed (product a b) = R.product (typed a) (typed b)
typed (lambda a b t) = R.lambda (typed a) (typed b) (typed t)
typed (apply′ {B = B} {a = a} f x) rewrite instantiate B a = R.apply′ (typed f) (typed x)
typed (let′ {v = v} {B = B} a x t) rewrite instantiate B v = R.let′ (typed a) (typed x) (typed t)
typed {Γ} (convert t b p) = R.convert (typed t) (typed b) (conversion Γ p)

valid : ∀ {Γ} → Valid Γ → R.Valid (context Γ)
valid nil✓ = R.nil✓
valid (param✓ g a) = R.param✓ (valid g) (typed a)
valid (local✓ g a v) = R.local✓ (valid g) (typed a) (typed v)

-- A forward reduction from a function term stays in the smaller grammar.
data Image : Term → T.Term → Set where
  variableI : ∀ i → Image (var i) (T.var i)
  universeI : ∀ i → Image (U i) (C.U i)
  atomI : ∀ c → Image (node (constant c) end) (T.node (T.constant c) T.end)
  piI : ∀ {A B a b} → Image A a → Image B b → Image (Pi A B) (T.Pi a b)
  lamI : ∀ {A B t a b u} → Image A a → Image B b → Image t u → Image (Lam A B t) (T.Lam a b u)
  appI : ∀ {f x g y} → Image f g → Image x y → Image (App f x) (T.App g y)
  letI : ∀ {A v t a w u} → Image A a → Image v w → Image t u → Image (Let A v t) (T.Let a w u)

image : ∀ t → Image t (embed t)
image (var i) = variableI i
image (U i) = universeI i
image (node (constant c) end) = atomI c
image (Pi A B) = piI (image A) (image B)
image (Lam A B t) = lamI (image A) (image B) (image t)
image (App f x) = appI (image f) (image x)
image (Let A v t) = letI (image A) (image v) (image t)

recover : ∀ {t w v} → Image t w → w C.⇒ v → Σ Term λ u → Both (t ⇒ u) (embed u ≡ v)
recover (variableI _) C.atom = _ , both atom refl
recover (universeI _) (C.keep C.done) = _ , both (keep done) refl
recover (atomI _) (C.keep C.done) = _ , both (keep done) refl
recover (piI A B) (C.keep (p C.▸ q C.▸ C.done)) with recover A p | recover B q
... | _ , both a refl | _ , both b refl = _ , both (keep (a ▸ b ▸ done)) refl
recover (lamI A B t) (C.keep (p C.▸ q C.▸ r C.▸ C.done)) with recover A p | recover B q | recover t r
... | _ , both a refl | _ , both b refl | _ , both c refl = _ , both (keep (a ▸ b ▸ c ▸ done)) refl
recover (appI (lamI _ _ t) x) (C.beta p q) with recover t p | recover x q
... | u , both a refl | y , both b refl = _ , both (beta a b) (instantiate u y)
recover (appI f x) (C.keep (p C.▸ q C.▸ C.done)) with recover f p | recover x q
... | _ , both a refl | _ , both b refl = _ , both (keep (a ▸ b ▸ done)) refl
recover (letI A v t) (C.keep (p C.▸ q C.▸ r C.▸ C.done)) with recover A p | recover v q | recover t r
... | _ , both a refl | _ , both b refl | _ , both c refl = _ , both (keep (a ▸ b ▸ c ▸ done)) refl
recover (letI _ v t) (C.zeta p q) with recover v p | recover t q
... | x , both a refl | u , both b refl = _ , both (zeta a b) (instantiate u x)

path : ∀ t {v} → C.Steps (embed t) v → Σ Term λ u → Both (t ≈ u) (embed u ≡ v)
path t C.stop = t , both equal refl
path t (p C.then ps) with recover (image t) p
... | u , both a refl with path u ps
...   | w , both b eq = w , both (chain (step a) b) eq

-- After reaching an image there is no literal whose fields can move.
exchange : ∀ {t u v} → Image t u → X.Across u v → Image t v
exchange (variableI i) X.leaf = variableI i
exchange (universeI i) (X.node′ X.nil) = universeI i
exchange (atomI i) (X.node′ X.nil) = atomI i
exchange (piI A B) (X.node′ (p X.∥ q X.∥ X.nil)) = piI (exchange A p) (exchange B q)
exchange (lamI A B t) (X.node′ (p X.∥ q X.∥ r X.∥ X.nil)) = lamI (exchange A p) (exchange B q) (exchange t r)
exchange (appI f x) (X.node′ (p X.∥ q X.∥ X.nil)) = appI (exchange f p) (exchange x q)
exchange (letI A v t) (X.node′ (p X.∥ q X.∥ r X.∥ X.nil)) = letI (exchange A p) (exchange v q) (exchange t r)

permute : ∀ {t u v} → Image t u → X.Permutes u v → Image t v
permute i C.stop = i
permute i (p C.then ps) = permute (exchange i p) ps

sameSource : ∀ {t u v} → Image t v → Image u v → t ≡ u
sameSource (variableI _) (variableI _) = refl
sameSource (universeI _) (universeI _) = refl
sameSource (atomI _) (atomI _) = refl
sameSource (piI A B) (piI a b) rewrite sameSource A a | sameSource B b = refl
sameSource (lamI A B t) (lamI a b u) rewrite sameSource A a | sameSource B b | sameSource t u = refl
sameSource (appI f x) (appI g y) rewrite sameSource f g | sameSource x y = refl
sameSource (letI A x t) (letI a y u) rewrite sameSource A a | sameSource x y | sameSource t u = refl

-- A backwards step might introduce a record. Use two forward paths instead.
reflect : ∀ t u → X.Converts (embed t) (embed u) → t ≈ u
reflect t u p with X.meet-up-to-order p
... | X.via left order right with path t left | path u right
...   | x , both a refl | y , both b refl with sameSource (permute (image x) order) (image y)
...     | refl = chain a (back b)

reflectIn : ∀ Γ t u → D.In (R.env (context Γ)) (embed t) (embed u) → In (env Γ) t u
reflectIn Γ t u p = fromExpanded (reflect _ _ converted)
  where
  converted : X.Converts (embed (sub (expand (env Γ)) t)) (embed (sub (expand (env Γ)) u))
  converted rewrite replace _ _ (entry Γ) t | replace _ _ (entry Γ) u = D.fullExpansion p
