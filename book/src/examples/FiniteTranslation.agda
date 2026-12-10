{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module FiniteTranslation where

open import FunctionTerms
open import FunctionConversion
open import LocalDefinitions using (asRenaming; expandShift; dropRaised)

-- The target lambda has only a domain. A fixed, inert slot reuses the raw term syntax.
pattern Bare A t = Lam A (U zero) t

guard : Term → Term → Term
guard B t = App (Bare B (var zero)) t

unused : Term → Term → Term → Term
unused A v b = App (Bare A (ren suc b)) v

encode : Term → Term
encode (var i) = var i
encode (U i) = U (suc i)
encode (node (constant c) end) = node (constant c) end
encode (Pi A B) = Pi (encode A) (encode B)
encode (Lam A B t) = Bare (encode A) (guard (encode B) (encode t))
encode (App f a) = App (encode f) (encode a)
encode (Let A v t) = unused (encode A) (encode v) (encode t [ encode v ])

renWeaken : ∀ ρ t → ren (liftR inner ρ) (ren suc t) ≡ ren suc (ren ρ t)
renWeaken ρ t = renRen (liftR inner ρ) suc (λ i → suc (ρ i)) (λ i → refl) t ∙
                sym (renRen suc ρ (λ i → suc (ρ i)) (λ i → refl) t)

renEncode : ∀ ρ t → encode (ren ρ t) ≡ ren ρ (encode t)
renEncode ρ (var i) = refl
renEncode ρ (U i) = refl
renEncode ρ (node (constant c) end) = refl
renEncode ρ (Pi A B) rewrite renEncode ρ A | renEncode (liftR inner ρ) B = refl
renEncode ρ (Lam A B t) rewrite renEncode ρ A | renEncode (liftR inner ρ) B
                                | renEncode (liftR inner ρ) t = refl
renEncode ρ (App f a) rewrite renEncode ρ f | renEncode ρ a = refl
renEncode ρ (Let A v t) rewrite renEncode ρ A | renEncode ρ v | renEncode (liftR inner ρ) t
                              | renWeaken ρ (encode t [ encode v ]) | renSingle ρ (encode t) (encode v) = refl

underSub : (d : Scope) (σ τ : Sub) → (∀ i → encode (σ i) ≡ τ i) →
           ∀ i → encode (liftS d σ i) ≡ liftS d τ i
underSub outer σ τ law i = law i
underSub inner σ τ law zero = refl
underSub inner σ τ law (suc i) = renEncode suc (σ i) ∙ cong (ren suc) (law i)

subEncode : (σ τ : Sub) → (∀ i → encode (σ i) ≡ τ i) →
            ∀ t → encode (sub σ t) ≡ sub τ (encode t)
subEncode σ τ law (var i) = law i
subEncode σ τ law (U i) = refl
subEncode σ τ law (node (constant c) end) = refl
subEncode σ τ law (Pi A B) rewrite subEncode σ τ law A
  | subEncode (liftS inner σ) (liftS inner τ) (underSub inner σ τ law) B = refl
subEncode σ τ law (Lam A B t) rewrite subEncode σ τ law A
  | subEncode (liftS inner σ) (liftS inner τ) (underSub inner σ τ law) B
  | subEncode (liftS inner σ) (liftS inner τ) (underSub inner σ τ law) t = refl
subEncode σ τ law (App f a) rewrite subEncode σ τ law f | subEncode σ τ law a = refl
subEncode σ τ law (Let A v t) rewrite subEncode σ τ law A | subEncode σ τ law v
  | subEncode (liftS inner σ) (liftS inner τ) (underSub inner σ τ law) t
  | expandShift τ (liftS inner τ) (λ i → refl) (encode t [ encode v ])
  | subSingle τ (encode t) (encode v) = refl

encodeSingle : ∀ t a → encode (t [ a ]) ≡ (encode t [ encode a ])
encodeSingle t a = subEncode (single a) (single (encode a)) atIndex t
  where
    atIndex : ∀ i → encode (single a i) ≡ single (encode a) i
    atIndex zero = refl
    atIndex (suc i) = refl

mutual
  subOne : ∀ {t u} (σ : Sub) → One t u → One (sub σ t) (sub σ u)
  subOne σ (contractApp {t = t} {a}) rewrite subSingle σ t a = contractApp
  subOne σ (contractLet {v = v} {t}) rewrite subSingle σ t v = contractLet
  subOne σ (inside p) = inside (subOneField σ p)

  subOneField : ∀ {ds} {ts us : Fields ds} (σ : Sub) →
    OneField ts us → OneField (subFields σ ts) (subFields σ us)
  subOneField σ (here {d} p) = here (subOne (liftS d σ) p)
  subOneField σ (later p) = later (subOneField σ p)

renOne : ∀ {t u} (ρ : Ren) → One t u → One (ren ρ t) (ren ρ u)
renOne {t} {u} ρ p rewrite sym (asRenaming ρ t) | sym (asRenaming ρ u) =
  subOne (λ i → var (ρ i)) p

data Plus : Term → Term → Set where
  first : ∀ {t u v} → One t u → Seq u v → Plus t v

asSeq : ∀ {t u} → Plus t u → Seq t u
asSeq (first p ps) = p then ps

follow : ∀ {t u v} → Plus t u → Seq u v → Plus t v
follow (first p ps) qs = first p (append ps qs)

mapPlus : (wrap : Term → Term) → (∀ {t u} → One t u → One (wrap t) (wrap u)) →
          ∀ {t u} → Plus t u → Plus (wrap t) (wrap u)
mapPlus wrap lift (first p ps) = first (lift p) (inTerm wrap lift ps)

-- Only these six target positions are needed to replay a source step.
data Frame : Set where
  piDomain piBody bareDomain bareBody function argument : Term → Frame

plug : Frame → Term → Term
plug (piDomain B) x = Pi x B
plug (piBody A) x = Pi A x
plug (bareDomain b) x = Bare x b
plug (bareBody A) x = Bare A x
plug (function a) x = App x a
plug (argument f) x = App f x

atFrame : ∀ f {t u} → One t u → One (plug f t) (plug f u)
atFrame (piDomain _) p = inside (here p)
atFrame (piBody _) p = inside (later (here p))
atFrame (bareDomain _) p = inside (here p)
atFrame (bareBody _) p = inside (later (later (here p)))
atFrame (function _) p = inside (here p)
atFrame (argument _) p = inside (later (here p))

inFrame : ∀ f {t u} → Plus t u → Plus (plug f t) (plug f u)
inFrame f = mapPlus (plug f) (atFrame f)

-- Changing the initializer may also change zero, one or many copies in the body.
inCopies : ∀ t {a b} → Seq a b → Seq (t [ a ]) (t [ b ])
inCopies t stop = stop
inCopies t (p then ps) = append (sequential (singleStep (stay t) (parallel p))) (inCopies t ps)

finish : ∀ {t u v} → One t u → u ≡ v → Plus t v
finish p refl = first p stop

simulate : ∀ {t u} → One t u → Plus (encode t) (encode u)
simulate (contractApp {t = t} {a}) rewrite encodeSingle t a =
  first contractApp (contractApp then stop)
simulate (contractLet {v = v} {t}) =
  finish contractApp (dropRaised (encode v) (encode t [ encode v ]) ∙ sym (encodeSingle t v))
simulate (inside {f = pi} (here {ts = B ▹ end} p)) = inFrame (piDomain (encode B)) (simulate p)
simulate (inside {f = pi} (later {t = A} (here {ts = end} p))) = inFrame (piBody (encode A)) (simulate p)
simulate (inside {f = app} (here {ts = a ▹ end} p)) = inFrame (function (encode a)) (simulate p)
simulate (inside {f = app} (later {t = f} (here {ts = end} p))) = inFrame (argument (encode f)) (simulate p)
simulate (inside {f = lam} (here {ts = B ▹ t ▹ end} p)) =
  inFrame (bareDomain (guard (encode B) (encode t))) (simulate p)
simulate (inside {f = lam} (later {t = A} (here {ts = t ▹ end} p))) =
  inFrame (bareBody (encode A)) (inFrame (function (encode t))
      (inFrame (bareDomain (var zero)) (simulate p)))
simulate (inside {f = lam} (later {t = A} (later {t = B} (here {ts = end} p)))) =
  inFrame (bareBody (encode A)) (inFrame (argument (Bare (encode B) (var zero))) (simulate p))
simulate (inside {f = def} (here {ts = v ▹ t ▹ end} p)) =
  inFrame (function (encode v)) (inFrame (bareDomain (ren suc (encode t [ encode v ]))) (simulate p))
simulate (inside {f = def} (later {t = A} (here {t = v} {u = w} {ts = t ▹ end} p))) =
  follow (inFrame (argument oldFunction) change)
         (inTerm (plug call) (atFrame call) (inTerm (plug body) (atFrame body) shiftedCopies))
  where
    change = simulate p
    oldFunction = Bare (encode A) (ren suc (encode t [ encode v ]))
    call = function (encode w)
    body = bareBody (encode A)
    shiftedCopies = inTerm (ren suc) (renOne suc) (inCopies (encode t) (asSeq change))
simulate (inside {f = def} (later {t = A} (later {t = v} (here {ts = end} p)))) =
  inFrame (function (encode v)) (inFrame (bareBody (encode A)) (mapPlus (ren suc) (renOne suc)
    (mapPlus (sub (single (encode v))) (subOne (single (encode v))) (simulate p))))

-- Under A : U 0, the declared result of this identity on A reduces beneath its binder.
annotationStep : One (Lam (var 0) (App (Lam (U 0) (U 0) (var 0)) (var 1)) (var 0))
                     (Lam (var 0) (var 1) (var 0))
annotationStep = inside (later (here contractApp))
