{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

open import Agda.Builtin.Bool using (Bool)
module RawExchange (records : Bool) where

open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawTerms records
open import RawConversion records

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
    exchange : ∀ {e js ks R S xs ys} (s : Swap js ks) → Across R S → Pairs xs ys →
               Across (Rec e js R xs) (Rec e ks S (swap s ys))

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
  slide (node′ (exchange {e = h} {S = S} s _ hs ∥ nil)) (projectβ {e} p ps) with slide-fields hs ps
  ... | ws , both qs js with projectβ {e} {h} {R = S} (move s p) (swapStep s qs)
  ...   | q rewrite same s p ws = _ , both q (chosen p js)

  slide-fields : ∀ {ds} {ts us vs : Fields ds} → Pairs ts us → ts ⇒ᶠ vs →
                 Σ (Fields ds) (λ ws → Both (us ⇒ᶠ ws) (Pairs vs ws))
  slide-fields nil done = _ , both done nil
  slide-fields (h ∥ hs) (p ▸ ps) with slide h p | slide-fields hs ps
  ... | _ , both q j | _ , both qs js = _ , both (q ▸ qs) (j ∥ js)

Permutes = Path Across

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

fixedUniverse : ∀ {i t} → Permutes (U i) t → t ≡ U i
fixedUniverse stop = refl
fixedUniverse (node′ nil then ps) = fixedUniverse ps

levels : ∀ {i j} → Converts (U i) (U j) → i ≡ j
levels eq with meet-up-to-order eq
... | via a h b rewrite universeSteps a | universeSteps b with fixedUniverse h
...   | refl = refl

-- A permutation can touch the field type and tail but never the declaration key.
columns : ∀ {e h k j A B C D} → Permutes (RCons e k A B) (RCons h j C D) →
          Both (k ≡ j) (Both (Permutes A C) (Permutes B D))
columns stop = both refl (both stop stop)
columns (node′ (p ∥ q ∥ nil) then ps) with columns ps
... | both e (both a b) = both e (both (p then a) (q then b))

fixedEnd : ∀ {e t} → Permutes (RNil e) t → t ≡ RNil e
fixedEnd stop = refl
fixedEnd (node′ nil then ps) = fixedEnd ps
