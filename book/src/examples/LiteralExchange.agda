{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module LiteralExchange where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawTerms true
open import RawConversion true
open import RecordReduction using (variable-only; Plain; PlainFields; closed)

-- A swap moves the key and its initializer together.
data Swap : List Nat → List Nat → Set where
  adjacent : ∀ {j k ks} → (j ≡ k → Empty) → Swap (j ∷ k ∷ ks) (k ∷ j ∷ ks)
  after : ∀ {i js ks} → Swap js ks → Swap (i ∷ js) (i ∷ ks)

swap : ∀ {js ks} → Swap js ks → Fields (slots js) → Fields (slots ks)
swap (adjacent _) (a ▹ b ▹ xs) = b ▹ a ▹ xs
swap (after s) (x ▹ xs) = x ▹ swap s xs

flip : ∀ {js ks} → Swap js ks → Swap ks js
flip (adjacent n) = adjacent (λ eq → n (sym eq))
flip (after s) = after (flip s)

undo : ∀ {js ks} (s : Swap js ks) xs → swap (flip s) (swap s xs) ≡ xs
undo (adjacent _) (_ ▹ _ ▹ _) = refl
undo (after s) (x ▹ xs) rewrite undo s xs = refl

absent : ∀ {i js ks} → Swap js ks → Absent i js → Absent i ks
absent (adjacent _) (miss a (miss b rest)) = miss b (miss a rest)
absent (after s) (miss a rest) = miss a (absent s rest)

move : ∀ {i js ks} → Swap js ks → Select i js → Select i ks
move (adjacent _) (first eq (miss n rest)) = skip n (first eq rest)
move (adjacent _) (skip n (first eq rest)) = first eq (miss n rest)
move (adjacent _) (skip n (skip m p)) = skip m (skip n p)
move (after s) (first eq rest) = first eq (absent s rest)
move (after s) (skip n p) = skip n (move s p)

same : ∀ {i js ks} (s : Swap js ks) (p : Select i js) xs →
       pick (move s p) (swap s xs) ≡ pick p xs
same (adjacent _) (first _ (miss _ _)) (_ ▹ _ ▹ _) = refl
same (adjacent _) (skip _ (first _ _)) (_ ▹ _ ▹ _) = refl
same (adjacent _) (skip _ (skip _ _)) (_ ▹ _ ▹ _) = refl
same (after s) (first _ _) (_ ▹ _) = refl
same (after s) (skip _ p) (_ ▹ xs) = same s p xs

-- Permit one swap at each literal. Substitution can copy a swapped argument.
infixr 8 _∥_
mutual
  data Across : Term → Term → Set where
    leaf : ∀ {i} → Across (var i) (var i)
    node′ : ∀ {f xs ys} → Pairs xs ys → Across (node f xs) (node f ys)
    exchange : ∀ {js ks R S xs ys} (s : Swap js ks) → Across R S → Pairs xs ys →
               Across (Rec on js R xs) (Rec on ks S (swap s ys))

  data Pairs : ∀ {ds} → Fields ds → Fields ds → Set where
    nil : Pairs end end
    _∥_ : ∀ {d ds t u} {xs ys : Fields ds} →
          Across t u → Pairs xs ys → Pairs (_▹_ {d} t xs) (u ▹ ys)

mutual
  unchanged : ∀ t → Across t t
  unchanged (var _) = leaf
  unchanged (node _ xs) = node′ (unchanged-fields xs)

  unchanged-fields : ∀ {ds} (xs : Fields ds) → Pairs xs xs
  unchanged-fields end = nil
  unchanged-fields (x ▹ xs) = unchanged x ∥ unchanged-fields xs

transpose : ∀ {js ks xs ys} (s : Swap js ks) → Pairs xs ys → Pairs (swap s xs) (swap s ys)
transpose (adjacent _) (p ∥ q ∥ ps) = q ∥ p ∥ ps
transpose (after s) (p ∥ ps) = p ∥ transpose s ps

mutual
  reverse : ∀ {t u} → Across t u → Across u t
  reverse leaf = leaf
  reverse (node′ ps) = node′ (reverse-fields ps)
  reverse (exchange {xs = xs} s p ps) with exchange (flip s) (reverse p) (transpose s (reverse-fields ps))
  ... | m rewrite undo s xs = m

  reverse-fields : ∀ {ds} {xs ys : Fields ds} → Pairs xs ys → Pairs ys xs
  reverse-fields nil = nil
  reverse-fields (p ∥ ps) = reverse p ∥ reverse-fields ps

module Map {E : Set} (w : Traversal E) (Law : E → E → Set)
           (at : ∀ {x y} → Law x y → ∀ i → Across (Traversal.at w x i) (Traversal.at w y i))
           (lift : ∀ d {x y} → Law x y → Law (Traversal.under w d x) (Traversal.under w d y)) where
  commutes : ∀ {js ks} (s : Swap js ks) y xs →
             walkFields w y (swap s xs) ≡ swap s (walkFields w y xs)
  commutes (adjacent _) y (_ ▹ _ ▹ _) = refl
  commutes (after s) y (_ ▹ xs) rewrite commutes s y xs = refl

  mutual
    term : ∀ {t u x y} → Law x y → Across t u → Across (walk w x t) (walk w y u)
    term h (leaf {i}) = at h i
    term h (node′ ps) = node′ (children h ps)
    term {y = y} h (exchange {ys = ys} s p ps) rewrite commutes s y ys =
      exchange s (term (lift outer h) p) (children h ps)

    children : ∀ {x y ds} {xs ys : Fields ds} → Law x y → Pairs xs ys →
               Pairs (walkFields w x xs) (walkFields w y ys)
    children h nil = nil
    children h (_∥_ {d} p ps) = term (lift d h) p ∥ children h ps

renamed : ∀ ρ {t u} → Across t u → Across (ren ρ t) (ren ρ u)
renamed ρ = Map.term names _≡_ (λ { refl i → leaf }) (λ d → cong (liftR d)) {x = ρ} refl

Related : Sub → Sub → Set
Related σ τ = ∀ i → Across (σ i) (τ i)

under : ∀ d {σ τ} → Related σ τ → Related (liftS d σ) (liftS d τ)
under outer h = h
under inner h zero = leaf
under inner h (suc i) = renamed suc (h i)

instantiate : ∀ {t u a b} → Across t u → Across a b → Across (t [ a ]) (u [ b ])
instantiate {a = a} {b} p q = Map.term terms Related (λ h i → h i) under {x = single a} {single b}
  (λ { zero → q ; (suc _) → leaf }) p

swapStep : ∀ {js ks xs ys} (s : Swap js ks) → xs ⇒ᶠ ys → swap s xs ⇒ᶠ swap s ys
swapStep (adjacent _) (p ▸ q ▸ ps) = q ▸ p ▸ ps
swapStep (after s) (p ▸ ps) = p ▸ swapStep s ps

chosen : ∀ {k ks xs ys} (p : Select k ks) → Pairs xs ys → Across (pick p xs) (pick p ys)
chosen (first _ _) (v ∥ _) = v
chosen (skip _ p) (_ ∥ ps) = chosen p ps

-- Complete a square with one parallel step and one exchange on each side.
mutual
  slide : ∀ {t u v} → Across t u → t ⇒ v → Σ Term (λ w → Both (u ⇒ w) (Across v w))
  slide leaf atom = _ , both atom leaf
  slide (node′ h) (keep ps) with slide-fields h ps
  ... | _ , both qs j = _ , both (keep qs) (node′ j)
  slide (exchange s h hs) (keep (p ▸ ps)) with slide h p | slide-fields hs ps
  ... | _ , both q j | _ , both qs js =
    _ , both (keep (q ▸ swapStep s qs)) (exchange s j js)
  slide (node′ (node′ (_ ∥ _ ∥ h ∥ nil) ∥ a ∥ nil)) (beta p r) with slide h p | slide a r
  ... | _ , both q j | _ , both b k = _ , both (beta q b) (instantiate j k)
  slide (node′ (_ ∥ a ∥ h ∥ nil)) (zeta r p) with slide h p | slide a r
  ... | _ , both q j | _ , both b k = _ , both (zeta b q) (instantiate j k)
  slide (node′ (node′ (_ ∥ hs) ∥ nil)) (projectβ p ps) with slide-fields hs ps
  ... | _ , both qs js = _ , both (projectβ p qs) (chosen p js)
  slide (node′ (exchange {S = S} s _ hs ∥ nil)) (projectβ {e} p ps) with slide-fields hs ps
  ... | ws , both qs js with projectβ {e} {on} {R = S} (move s p) (swapStep s qs)
  ...   | q rewrite same s p ws = _ , both q (chosen p js)

  slide-fields : ∀ {ds} {ts us vs : Fields ds} → Pairs ts us → ts ⇒ᶠ vs →
                 Σ (Fields ds) (λ ws → Both (us ⇒ᶠ ws) (Pairs vs ws))
  slide-fields nil done = _ , both done nil
  slide-fields (h ∥ hs) (p ▸ ps) with slide h p | slide-fields hs ps
  ... | _ , both q j | _ , both qs js = _ , both (q ▸ qs) (j ∥ js)

Permutes = Path Across

-- Lift a path past an entry that keeps its position.
prefix : ∀ {js ks R S xs ys} i v → Permutes (Rec on js R xs) (Rec on ks S ys) →
         Permutes (Rec on (i ∷ js) R (v ▹ xs)) (Rec on (i ∷ ks) S (v ▹ ys))
prefix i v stop = stop
prefix i v (node′ (p ∥ ps) then rest) = node′ (p ∥ unchanged v ∥ ps) then prefix i v rest
prefix i v (exchange s p ps then rest) =
  exchange (after s) p (unchanged v ∥ ps) then prefix i v rest

invert : ∀ {t u} → Permutes t u → Permutes u t
invert stop = stop
invert (p then ps) = append (invert ps) (reverse p then stop)

along : ∀ {t u v} → Across t u → Steps t v → Σ Term (λ w → Both (Steps u w) (Across v w))
along h stop = _ , both stop h
along h (p then ps) with slide h p
... | _ , both q j with along j ps
...   | _ , both qs k = _ , both (q then qs) k

across : ∀ {t u v} → Permutes t u → Steps t v → Σ Term (λ w → Both (Steps u w) (Permutes v w))
across stop ps = _ , both ps stop
across (h then hs) ps with along h ps
... | _ , both qs j with across hs qs
...   | _ , both rs js = _ , both rs (j then js)

-- The two forward paths need only meet up to exchange.
data Meeting (t u : Term) : Set where
  via : ∀ {v w} → Steps t v → Permutes v w → Steps u w → Meeting t u

data Converts : Term → Term → Set where
  reduces : ∀ {t u} → t ≈ u → Converts t u
  swaps : ∀ {t u} → Across t u → Converts t u
  backwards : ∀ {t u} → Converts t u → Converts u t
  follows : ∀ {t u v} → Converts t u → Converts u v → Converts t v

-- Join the two paths from the middle term and move the exchanges past the join.
combine : ∀ {t u v} → Meeting t u → Meeting u v → Meeting t v
combine (via ts p us) (via us′ q vs) with confluent us us′
... | meet _ a b with across (invert p) a | across q b
...   | _ , both l f | _ , both r g = via (append ts l) (append (invert f) g) (append vs r)

meet-up-to-order : ∀ {t u} → Converts t u → Meeting t u
meet-up-to-order (reduces p) with commonReduct p
... | meet _ a b = via a stop b
meet-up-to-order (swaps p) = via stop (p then stop) stop
meet-up-to-order (backwards p) with meet-up-to-order p
... | via a h b = via b (invert h) a
meet-up-to-order (follows p q) = combine (meet-up-to-order p) (meet-up-to-order q)

by-order : ∀ {t u} → Permutes t u → Converts t u
by-order stop = reduces equal
by-order (p then ps) = follows (swaps p) (by-order ps)

sufficient : ∀ {t u} → Meeting t u → Converts t u
sufficient (via a p b) = follows (reduces (fromSteps a))
  (follows (by-order p) (backwards (reduces (fromSteps b))))

fixed : ∀ {i t} → Permutes (var i) t → t ≡ var i
fixed stop = refl
fixed (leaf then ps) = fixed ps

no-eta : ∀ {i ks R xs} → Converts (var i) (Rec on ks R xs) → Empty
no-eta eq with meet-up-to-order eq
... | via a h b rewrite variable-only a | fixed h = RecordReduction.no-variable b

-- A forward reduction from a literal preserves every key and the annotation position.
data FromLiteral (ks : List Nat) (R : Term) (xs : Fields (slots ks)) : Term → Set where
  stays : ∀ {S ys} → Steps R S → (∀ {k} (p : Select k ks) → Steps (pick p xs) (pick p ys)) →
          FromLiteral ks R xs (Rec on ks S ys)

shape : ∀ {ks R xs t} → Steps (Rec on ks R xs) t → FromLiteral ks R xs t
shape stop = stays stop (λ _ → stop)
shape (keep (p ▸ ps) then rest) with shape rest
... | stays a b = stays (p then a) (λ k → pickStep k ps then b k)

annotation-path : ∀ {js ks R S xs ys} → Permutes (Rec on js R xs) (Rec on ks S ys) → Permutes R S
annotation-path stop = stop
annotation-path (node′ (h ∥ _) then more) = h then annotation-path more
annotation-path (exchange _ h _ then more) = h then annotation-path more

fields : ∀ {k js ks R S xs ys} → Permutes (Rec on js R xs) (Rec on ks S ys) →
         (p : Select k js) → Σ (Select k ks) (λ q → Permutes (pick p xs) (pick q ys))
fields stop p = p , stop
fields (node′ (_ ∥ h) then more) p with fields more p
... | q , ps = q , (chosen p h then ps)
fields (exchange {ys = zs} s _ h then more) p with fields more (move s p)
... | q , ps rewrite same s p zs = q , (chosen p h then ps)

annotations : ∀ {js ks R S xs ys} → Converts (Rec on js R xs) (Rec on ks S ys) → Converts R S
annotations eq with meet-up-to-order eq
... | via a h b with shape a | shape b
...   | stays l _ | stays r _ = sufficient (via l (annotation-path h) r)

field-at : ∀ {k js ks R S xs ys} → Converts (Rec on js R xs) (Rec on ks S ys) →
           (p : Select k js) → Σ (Select k ks) (λ q → Converts (pick p xs) (pick q ys))
field-at eq p with meet-up-to-order eq
... | via a h b with shape a | shape b
...   | stays _ l | stays _ r with fields h p
...     | q , ps = q , sufficient (via (l p) ps (r q))

-- Exchange adds no equalities between terms of the function fragment.
mutual
  inert : ∀ {t u} → Plain t → Across t u → t ≡ u
  inert _ leaf = refl
  inert (both _ ps) (node′ h) rewrite inert-fields ps h = refl
  inert (both () _) (exchange _ _ _)

  inert-fields : ∀ {ds} {xs ys : Fields ds} → PlainFields xs → Pairs xs ys → xs ≡ ys
  inert-fields _ nil = refl
  inert-fields (both p ps) (h ∥ hs) rewrite inert p h | inert-fields ps hs = refl

fixed-plain : ∀ {t u} → Plain t → Permutes t u → t ≡ u
fixed-plain p stop = refl
fixed-plain p (h then hs) with inert p h
... | refl = fixed-plain p hs

remains : ∀ {t u} → Plain t → Seq t u → Plain u
remains p stop = p
remains p (r then rs) = remains (closed p r) rs

conservative : ∀ {t u} → Plain t → Plain u → Converts t u →
               Join (Path RecordReduction.PlainStep) t u
conservative p q eq with meet-up-to-order eq
... | via a h b with fixed-plain (remains p (ordinarySteps a)) h
...   | refl = meet _ (RecordReduction.restrict p (ordinarySteps a))
                       (RecordReduction.restrict q (ordinarySteps b))

-- The function checker also needs to recover both parts of a product.
components : ∀ {A B C D} → Permutes (Pi A B) (Pi C D) → Both (Permutes A C) (Permutes B D)
components stop = both stop stop
components (node′ (p ∥ q ∥ nil) then more) with components more
... | both ps qs = both (p then ps) (q then qs)

products : ∀ {A B C D} → Converts (Pi A B) (Pi C D) → Both (Converts A C) (Converts B D)
products eq with meet-up-to-order eq
... | via a h b with piSteps a | piSteps b
...   | product l m | product r n with components h
...     | both p q = both (sufficient (via l p r)) (sufficient (via m q n))

module Example where
  A = Rec on (0 ∷ 1 ∷ []) (var 2) (var 0 ▹ var 1 ▹ end)
  B = Rec on (1 ∷ 0 ∷ []) (var 2) (var 1 ▹ var 0 ▹ end)
  wrong = Rec on (1 ∷ 0 ∷ []) (var 2) (var 0 ▹ var 1 ▹ end)

  together : Across A B
  together = exchange (adjacent (λ ())) leaf (leaf ∥ leaf ∥ nil)

  -- Substitution copies the same argument into the annotation and the initializer.
  copy : Term → Term
  copy x = Rec on (2 ∷ []) (App (var 3) x) (x ▹ end)
  body = Rec on (2 ∷ []) (App (var 4) (var 0)) (var 0 ▹ end)

  duplicated : Across (copy A) (copy B)
  duplicated = instantiate {body} {body} (unchanged body) together

  distinct : Converts (var 0) (var 1) → Empty
  distinct eq with meet-up-to-order eq
  ... | via a h b rewrite variable-only a | variable-only b with fixed h
  ...   | ()

  names-only : Converts A wrong → Empty
  names-only eq with field-at eq (first refl (miss (λ ()) none))
  ... | first () _ , _
  ... | skip _ (first _ _) , p = distinct p
