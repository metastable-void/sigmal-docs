{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

open import Agda.Builtin.Bool using (Bool)
module RawConversion (records : Bool) where

open import RawTerms records

data Empty : Set where

-- A projection needs exactly one occurrence of its key, even before typing.
data Absent (k : Nat) : List Nat → Set where
  none : Absent k []
  miss : ∀ {j ks} → (k ≡ j → Empty) → Absent k ks → Absent k (j ∷ ks)

data Select (k : Nat) : List Nat → Set where
  first : ∀ {j ks} → k ≡ j → Absent k ks → Select k (j ∷ ks)
  skip : ∀ {j ks} → (k ≡ j → Empty) → Select k ks → Select k (j ∷ ks)

pick : ∀ {k ks} → Select k ks → Fields (slots ks) → Term
pick (first _ _) (t ▹ ts) = t
pick (skip _ p) (t ▹ ts) = pick p ts

agrees : ∀ {k ks} (p q : Select k ks) xs → pick p xs ≡ pick q xs
agrees (first _ _) (first _ _) (_ ▹ _) = refl
agrees (first eq _) (skip n _) _ with n eq
... | ()
agrees (skip n _) (first eq _) _ with n eq
... | ()
agrees (skip _ p) (skip _ q) (_ ▹ xs) = agrees p q xs

pickWalk : ∀ {E k ks} (w : Traversal E) e (p : Select k ks) xs →
           Traversal.under w outer e ≡ e →
           walk w e (pick p xs) ≡ pick p (walkFields w e xs)
pickWalk w e (first _ _) (_ ▹ _) eq rewrite eq = refl
pickWalk w e (skip _ p) (_ ▹ xs) eq = pickWalk w e p xs eq

-- A parallel step may contract several redexes already in the source.
infix 4 _⇒_ _⇒ᶠ_
mutual
  data _⇒_ : Term → Term → Set where
    atom : ∀ {i} → var i ⇒ var i
    keep : ∀ {f ts us} → ts ⇒ᶠ us → node f ts ⇒ node f us
    beta : ∀ {A B t t′ a a′} → t ⇒ t′ → a ⇒ a′ →
           App (Lam A B t) a ⇒ (t′ [ a′ ])
    zeta : ∀ {A v v′ t t′} → v ⇒ v′ → t ⇒ t′ → Let A v t ⇒ (t′ [ v′ ])
    projectβ : ∀ {e h k ks R xs ys} (p : Select k ks) → xs ⇒ᶠ ys →
               Get e k (Rec h ks R xs) ⇒ pick p ys

  data _⇒ᶠ_ : ∀ {ds} → Fields ds → Fields ds → Set where
    done : end ⇒ᶠ end
    _▸_ : ∀ {d ds t u} {ts us : Fields ds} →
          t ⇒ u → ts ⇒ᶠ us → (_▹_ {d} t ts) ⇒ᶠ (u ▹ us)

infixr 8 _▸_

mutual
  stay : (t : Term) → t ⇒ t
  stay (var i) = atom
  stay (node f ts) = keep (stayFields ts)

  stayFields : ∀ {ds} (ts : Fields ds) → ts ⇒ᶠ ts
  stayFields end = done
  stayFields (t ▹ ts) = stay t ▸ stayFields ts

mutual
  renStep : ∀ {t u} (ρ : Ren) → t ⇒ u → ren ρ t ⇒ ren ρ u
  renStep ρ atom = atom
  renStep ρ (keep ps) = keep (renFieldsStep ρ ps)
  renStep ρ (beta {t′ = t′} {a′ = a′} p q) rewrite renSingle ρ t′ a′ =
    beta (renStep (liftR inner ρ) p) (renStep ρ q)
  renStep ρ (zeta {v′ = v′} {t′ = t′} p q) rewrite renSingle ρ t′ v′ =
    zeta (renStep ρ p) (renStep (liftR inner ρ) q)
  renStep ρ (projectβ {ys = ys} p ps) rewrite pickWalk names ρ p ys refl =
    projectβ p (renFieldsStep ρ ps)

  renFieldsStep : ∀ {ds} {ts us : Fields ds} (ρ : Ren) →
    ts ⇒ᶠ us → renFields ρ ts ⇒ᶠ renFields ρ us
  renFieldsStep ρ done = done
  renFieldsStep ρ (_▸_ {d} p ps) = renStep (liftR d ρ) p ▸ renFieldsStep ρ ps

liftRelated : (d : Scope) (σ τ : Sub) → ((i : Nat) → σ i ⇒ τ i) →
              (i : Nat) → liftS d σ i ⇒ liftS d τ i
liftRelated outer σ τ law i = law i
liftRelated inner σ τ law zero = atom
liftRelated inner σ τ law (suc i) = renStep suc (law i)

mutual
  subStep : ∀ {t u} (σ τ : Sub) → ((i : Nat) → σ i ⇒ τ i) →
            t ⇒ u → sub σ t ⇒ sub τ u
  subStep σ τ law (atom {i}) = law i
  subStep σ τ law (keep ps) = keep (subFieldsStep σ τ law ps)
  subStep σ τ law (beta {t′ = t′} {a′ = a′} p q) rewrite subSingle τ t′ a′ =
    beta (subStep (liftS inner σ) (liftS inner τ) (liftRelated inner σ τ law) p)
         (subStep σ τ law q)
  subStep σ τ law (zeta {v′ = v′} {t′ = t′} p q) rewrite subSingle τ t′ v′ =
    zeta (subStep σ τ law p)
         (subStep (liftS inner σ) (liftS inner τ) (liftRelated inner σ τ law) q)
  subStep σ τ law (projectβ {ys = ys} p ps) rewrite pickWalk terms τ p ys refl =
    projectβ p (subFieldsStep σ τ law ps)

  subFieldsStep : ∀ {ds} {ts us : Fields ds} (σ τ : Sub) →
    ((i : Nat) → σ i ⇒ τ i) → ts ⇒ᶠ us → subFields σ ts ⇒ᶠ subFields τ us
  subFieldsStep σ τ law done = done
  subFieldsStep σ τ law (_▸_ {d} p ps) =
    subStep (liftS d σ) (liftS d τ) (liftRelated d σ τ law) p ▸
    subFieldsStep σ τ law ps

singleStep : ∀ {t u a b} → t ⇒ u → a ⇒ b → (t [ a ]) ⇒ (u [ b ])
singleStep {a = a} {b} p q = subStep (single a) (single b) each p
  where
    each : (i : Nat) → single a i ⇒ single b i
    each zero = q
    each (suc i) = atom

record Join {A : Set} (R : A → A → Set) (x y : A) : Set where
  constructor meet
  pattern
  field
    common : A
    left   : R x common
    right  : R y common

pickStep : ∀ {k ks xs ys} (p : Select k ks) → xs ⇒ᶠ ys → pick p xs ⇒ pick p ys
pickStep (first _ _) (t ▸ ts) = t
pickStep (skip _ p) (t ▸ ts) = pickStep p ts

mutual
  diamond : ∀ {t u v} → t ⇒ u → t ⇒ v → Join _⇒_ u v
  diamond atom atom = meet _ atom atom
  diamond (keep ps) (keep qs) with diamondFields ps qs
  ... | meet ws p q = meet _ (keep p) (keep q)
  diamond (beta p a) (beta q b) with diamond p q | diamond a b
  ... | meet t p′ q′ | meet v a′ b′ =
    meet (t [ v ]) (singleStep p′ a′) (singleStep q′ b′)
  diamond (keep (keep (_ ▸ _ ▸ p ▸ done) ▸ a ▸ done)) (beta q b)
    with diamond p q | diamond a b
  ... | meet t p′ q′ | meet v a′ b′ =
    meet (t [ v ]) (beta p′ a′) (singleStep q′ b′)
  diamond (beta p a) (keep (keep (_ ▸ _ ▸ q ▸ done) ▸ b ▸ done))
    with diamond p q | diamond a b
  ... | meet t p′ q′ | meet v a′ b′ =
    meet (t [ v ]) (singleStep p′ a′) (beta q′ b′)
  diamond (zeta a p) (zeta b q) with diamond a b | diamond p q
  ... | meet v a′ b′ | meet t p′ q′ =
    meet (t [ v ]) (singleStep p′ a′) (singleStep q′ b′)
  diamond (keep (_ ▸ a ▸ p ▸ done)) (zeta b q) with diamond a b | diamond p q
  ... | meet v a′ b′ | meet t p′ q′ =
    meet (t [ v ]) (zeta a′ p′) (singleStep q′ b′)
  diamond (zeta a p) (keep (_ ▸ b ▸ q ▸ done)) with diamond a b | diamond p q
  ... | meet v a′ b′ | meet t p′ q′ =
    meet (t [ v ]) (singleStep p′ a′) (zeta b′ q′)

  diamond (projectβ p ps) (projectβ {ys = zs} q qs)
    rewrite agrees q p zs with diamondFields ps qs
  ... | meet ws l r = meet (pick p ws) (pickStep p l) (pickStep p r)
  diamond (keep (keep (_ ▸ ps) ▸ done)) (projectβ p qs) with diamondFields ps qs
  ... | meet ws l r = meet (pick p ws) (projectβ p l) (pickStep p r)
  diamond (projectβ p ps) (keep (keep (_ ▸ qs) ▸ done)) with diamondFields ps qs
  ... | meet ws l r = meet (pick p ws) (pickStep p l) (projectβ p r)

  diamondFields : ∀ {ds} {ts us vs : Fields ds} →
                  ts ⇒ᶠ us → ts ⇒ᶠ vs → Join _⇒ᶠ_ us vs
  diamondFields done done = meet end done done
  diamondFields (p ▸ ps) (q ▸ qs) with diamond p q | diamondFields ps qs
  ... | meet t p′ q′ | meet ts ps′ qs′ = meet (t ▹ ts) (p′ ▸ ps′) (q′ ▸ qs′)

data Path {A : Set} (R : A → A → Set) : A → A → Set where
  stop : ∀ {x} → Path R x x
  _then_ : ∀ {x y z} → R x y → Path R y z → Path R x z

infixr 6 _then_

append : ∀ {A} {R : A → A → Set} {x y z} → Path R x y → Path R y z → Path R x z
append stop qs = qs
append (p then ps) qs = p then append ps qs

Steps = Path _⇒_

strip : ∀ {x y z} → x ⇒ y → Steps x z → Join Steps y z
strip p stop = meet _ stop (p then stop)
strip p (q then qs) with diamond p q
... | meet w p′ q′ with strip q′ qs
... | meet v ws zs = meet v (p′ then ws) zs

confluent : ∀ {x y z} → Steps x y → Steps x z → Join Steps y z
confluent stop qs = meet _ qs stop
confluent (p then ps) qs with strip p qs
... | meet w ps′ qs′ with confluent ps ps′
... | meet v ys ws = meet v ys (append qs′ ws)

infix 4 _≈_
data _≈_ : Term → Term → Set where
  equal : ∀ {x} → x ≈ x
  step : ∀ {x y} → x ⇒ y → x ≈ y
  back : ∀ {x y} → x ≈ y → y ≈ x
  chain : ∀ {x y z} → x ≈ y → y ≈ z → x ≈ z

commonReduct : ∀ {x y} → x ≈ y → Join Steps x y
commonReduct equal = meet _ stop stop
commonReduct (step p) = meet _ (p then stop) stop
commonReduct (back p) with commonReduct p
... | meet w xs ys = meet w ys xs
commonReduct (chain p q) with commonReduct p | commonReduct q
... | meet u xs ys | meet v ys′ zs with confluent ys ys′
... | meet w us vs = meet w (append xs us) (append zs vs)

fromSteps : ∀ {x y} → Steps x y → x ≈ y
fromSteps stop = equal
fromSteps (p then ps) = chain (step p) (fromSteps ps)

-- A product can reduce only in its domain and its bound codomain.
data FromPi (A B : Term) : Term → Set where
  product : ∀ {C D} → Steps A C → Steps B D → FromPi A B (Pi C D)

piSteps : ∀ {A B t} → Steps (Pi A B) t → FromPi A B t
piSteps stop = product stop stop
piSteps (keep (p ▸ q ▸ done) then ps) with piSteps ps
... | product ds cs = product (p then ds) (q then cs)

data Both (P Q : Set) : Set where
  both : P → Q → Both P Q

piInjective : ∀ {A B C D} → Pi A B ≈ Pi C D → Both (A ≈ C) (B ≈ D)
piInjective p with commonReduct p
... | meet t ps qs with piSteps ps | piSteps qs
... | product as bs | product cs ds =
  both (chain (fromSteps as) (back (fromSteps cs)))
       (chain (fromSteps bs) (back (fromSteps ds)))

pattern U i = node (universe i) end

universeSteps : ∀ {i t} → Steps (U i) t → t ≡ U i
universeSteps stop = refl
universeSteps (keep done then ps) = universeSteps ps

universeInjective : ∀ {i j} → U i ≈ U j → i ≡ j
universeInjective p with commonReduct p
... | meet t ps qs with universeSteps ps | universeSteps qs
... | refl | refl = refl

-- Relate parallel steps to ordinary contraction at a single position.
mutual
  data One : Term → Term → Set where
    contractApp : ∀ {A B t a} → One (App (Lam A B t) a) (t [ a ])
    contractLet : ∀ {A v t} → One (Let A v t) (t [ v ])
    contractGet : ∀ {e h k ks R xs} (p : Select k ks) → One (Get e k (Rec h ks R xs)) (pick p xs)
    inside : ∀ {f ts us} → OneField ts us → One (node f ts) (node f us)

  data OneField : ∀ {ds} → Fields ds → Fields ds → Set where
    here : ∀ {d ds t u} {ts : Fields ds} →
           One t u → OneField (_▹_ {d} t ts) (u ▹ ts)
    later : ∀ {d ds t} {ts us : Fields ds} →
            OneField ts us → OneField (_▹_ {d} t ts) (t ▹ us)

mutual
  parallel : ∀ {x y} → One x y → x ⇒ y
  parallel (contractApp {t = t} {a}) = beta (stay t) (stay a)
  parallel (contractLet {v = v} {t}) = zeta (stay v) (stay t)
  parallel (contractGet p) = projectβ p (stayFields _)
  parallel (inside p) = keep (parallelField p)

  parallelField : ∀ {ds} {ts us : Fields ds} → OneField ts us → ts ⇒ᶠ us
  parallelField (here {ts = ts} p) = parallel p ▸ stayFields ts
  parallelField (later {t = t} p) = stay t ▸ parallelField p

Seq = Path One

inTerm : ∀ (wrap : Term → Term) →
         (∀ {t u} → One t u → One (wrap t) (wrap u)) →
         ∀ {t u} → Seq t u → Seq (wrap t) (wrap u)
inTerm wrap lift stop = stop
inTerm wrap lift (p then ps) = lift p then inTerm wrap lift ps

mutual
  sequential : ∀ {t u} → t ⇒ u → Seq t u
  sequential atom = stop
  sequential (keep {f} ps) = sequentialFields (node f) inside ps
  sequential (beta {A} {B} {t′ = t′} {a} p q) =
    append (inTerm (λ x → App (Lam A B x) a)
                    (λ r → inside (here (inside (later (later (here r))))))
                    (sequential p))
      (append (inTerm (App (Lam A B t′)) (λ r → inside (later (here r))) (sequential q))
               (contractApp then stop))
  sequential (zeta {A} {v′ = v′} {t} p q) =
    append (inTerm (λ w → Let A w t) (λ r → inside (later (here r))) (sequential p))
      (append (inTerm (Let A v′) (λ r → inside (later (later (here r)))) (sequential q))
               (contractLet then stop))

  sequential (projectβ {e} {h} {k} {ks} {R} p ps) =
    append (sequentialFields (λ xs → Get e k (Rec h ks R xs))
             (λ q → inside (here (inside (later q)))) ps)
           (contractGet p then stop)

  sequentialFields : ∀ {ds} (wrap : Fields ds → Term) →
    (∀ {ts us} → OneField ts us → One (wrap ts) (wrap us)) →
    ∀ {ts us} → ts ⇒ᶠ us → Seq (wrap ts) (wrap us)
  sequentialFields wrap lift done = stop
  sequentialFields wrap lift (_▸_ {u = u} {ts} p ps) =
    append (inTerm (λ x → wrap (x ▹ ts)) (λ r → lift (here r)) (sequential p))
            (sequentialFields (λ xs → wrap (u ▹ xs)) (λ r → lift (later r)) ps)

ordinarySteps : ∀ {t u} → Steps t u → Seq t u
ordinarySteps stop = stop
ordinarySteps (p then ps) = append (sequential p) (ordinarySteps ps)

ordinaryJoin : ∀ {t u} → t ≈ u → Join Seq t u
ordinaryJoin p with commonReduct p
... | meet v ts us = meet v (ordinarySteps ts) (ordinarySteps us)

distinctLevels : U zero ≈ U (suc zero) → Empty
distinctLevels p with universeInjective p
... | ()

data Neutral : Term → Set where
  variableHead : ∀ i → Neutral (var i)
  opaqueHead : ∀ c → Neutral (node (constant c) end)
  applied : ∀ {f a} → Neutral f → Neutral (App f a)

neutralStep : ∀ {t u} → Neutral t → t ⇒ u → Neutral u
neutralStep (variableHead i) atom = variableHead i
neutralStep (opaqueHead c) (keep done) = opaqueHead c
neutralStep (applied f) (keep (p ▸ q ▸ done)) = applied (neutralStep f p)
neutralStep (applied ()) (beta p q)

neutralSteps : ∀ {t u} → Neutral t → Steps t u → Neutral u
neutralSteps h stop = h
neutralSteps h (p then ps) = neutralSteps (neutralStep h p) ps

productIsNotNeutral : ∀ {A B t} → Neutral t → Pi A B ≈ t → Empty
productIsNotNeutral h p with commonReduct p
... | meet t ps qs with piSteps ps | neutralSteps h qs
... | product _ _ | ()

universeIsNotNeutral : ∀ {i t} → Neutral t → U i ≈ t → Empty
universeIsNotNeutral h p with commonReduct p
... | meet t ps qs with universeSteps ps | neutralSteps h qs
... | refl | ()

productIsNotUniverse : ∀ {A B i} → Pi A B ≈ U i → Empty
productIsNotUniverse p with commonReduct p
... | meet t ps qs with piSteps ps | universeSteps qs
... | product _ _ | ()
