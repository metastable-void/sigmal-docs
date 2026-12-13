{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordTyping where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawTerms true
open import RawConversion true
open import RawDefinitions true
open import RawTyping true

-- A declaration can reduce inside the field type or under its binder.
data FromCons (k : Nat) (A B : Term) : Term → Set where
  parts : ∀ {C D} → Steps A C → Steps B D → FromCons k A B (RCons on k C D)

consSteps : ∀ {k A B t} → Steps (RCons on k A B) t → FromCons k A B t
consSteps stop = parts stop stop
consSteps (keep (p ▸ q ▸ done) then ps) with consSteps ps
... | parts a b = parts (p then a) (q then b)

nilSteps : ∀ {t} → Steps (RNil on) t → t ≡ RNil on
nilSteps stop = refl
nilSteps (keep done then ps) = nilSteps ps

disjoint : ∀ {Γ k A B} → In Γ (RNil on) (RCons on k A B) → Empty
disjoint p with commonReduct (expanded p)
... | meet _ a b with nilSteps a | consSteps b
...   | () | parts _ _

split : ∀ {Γ k j A B C D} → In Γ (RCons on k A B) (RCons on j C D) →
        Both (k ≡ j) (Both (In Γ A C) (In (assume Γ) B D))
split {Γ} p with commonReduct (expanded p)
... | meet _ a b with consSteps a | consSteps b
...   | parts a b | parts c d = both refl
  (both (fromExpanded (chain (fromSteps a) (back (fromSteps c))))
        (fromExpanded {Γ = assume Γ} (chain (fromSteps b) (back (fromSteps d)))))

-- The initializer and the projection can specialize different convertible tails.
advance : ∀ {Γ js xs k B D} T (p : Select k js) → In (assume Γ) B D →
          In Γ (B [ pick p xs ]) (D [ Get on k (Rec on js T xs) ])
advance {js = js} {xs} {k} {D = D} T p eq = trans (substIn (single (pick p xs)) (supply _) eq)
  (instances (single (pick p xs)) (single (Get on k (Rec on js T xs))) D
    (λ { zero → raw (back (step (projectβ p (stayFields xs)))) ; (suc _) → raw equal }))

Selection : Context → (js : List Nat) → Fields (slots js) → Nat → Term → Set
Selection Γ js xs k A = Σ (Select k js) (λ p → Γ ⊢ pick p xs ∶ A)

selected : ∀ {Γ js xs k R S A} T → Entries on Γ js xs R →
           Field on (Rec on js T xs) k S A → In (env Γ) R S → Formed Γ A →
           Selection Γ js xs k A
selected T complete head eq _ with disjoint eq
... | ()
selected T complete (next _) eq _ with disjoint eq
... | ()
selected T (value q v rest) head eq (atLevel _ a) with split eq
... | both refl (both types _) = q , convert v a types
selected {xs = xs} T (value q v rest) (next f) eq a with split eq
... | both refl (both _ tails) = selected T rest f (advance {xs = xs} T q tails) a

-- Peel conversions off the receiver. Its annotation must convert to the row
-- used for checking the entries and to the row used by the projection.
fromLiteral : ∀ {Γ js xs k R S T A} → Γ ⊢ Rec on js T xs ∶ R →
              Field on (Rec on js T xs) k S A → In (env Γ) R S → Formed Γ A →
              Selection Γ js xs k A
fromLiteral (convert r _ e) f eq a = fromLiteral r f (trans e eq) a
fromLiteral (literal′ _ _ e _ entries) f eq a = selected _ entries f (trans (reverse e) eq) a

projectionβ : ∀ {Γ js xs k T A} → Γ ⊢ Get on k (Rec on js T xs) ∶ A →
              Selection Γ js xs k A
projectionβ (convert t b eq) with projectionβ t
... | p , v = p , convert v b eq
projectionβ (get′ h r f) = fromLiteral r f (raw equal) (fieldFormed h (get′ h r) f)

computes : ∀ {Γ js xs k T A} → Γ ⊢ Get on k (Rec on js T xs) ∶ A →
           Σ Term (λ v → Both (One (Get on k (Rec on js T xs)) v) (Γ ⊢ v ∶ A))
computes t with projectionβ t
... | p , v = _ , both (contractGet p) v

preserves : ∀ {Γ js xs k T A} → Γ ⊢ Get on k (Rec on js T xs) ∶ A →
            (p : Select k js) → Γ ⊢ pick p xs ∶ A
preserves {xs = xs} t p with projectionβ t
... | q , v rewrite agrees p q xs = v

module Example where
  -- A : U 0, x : A. Declare Carrier, transform, item. Supply them in reverse.
  Γ = param (param nil (U 0)) (var 0)
  R = RCons on 10 (U 0) (RCons on 20 (Pi (var 0) (var 1)) (RCons on 30 (var 1) (RNil on)))
  row : ∀ {Δ} → Row on Δ (10 ∷ 20 ∷ 30 ∷ []) R 1
  row = column (miss (λ ()) (miss (λ ()) none)) (universe′ 0)
    (column (miss (λ ()) none) (product (variable′ hereP) (variable′ (skipP hereP)))
      (column none (variable′ (skipP hereP)) emptyRow))

  annotation = Let (U 1) R (var 0)
  expose : ∀ {E} → In E annotation R
  expose = raw (step (zeta (stay R) atom))

  keys = 30 ∷ 20 ∷ 10 ∷ []
  idA = Lam (var 1) (var 2) (var 0)
  xs : Fields (slots keys)
  xs = var 0 ▹ idA ▹ var 1 ▹ end
  r = Rec on keys annotation xs

  carrier : Select 10 keys
  carrier = skip (λ ()) (skip (λ ()) (first refl none))
  method : Select 20 keys
  method = skip (λ ()) (first refl (miss (λ ()) none))
  item : Select 30 keys
  item = first refl (miss (λ ()) (miss (λ ()) none))

  cover : Covers (10 ∷ 20 ∷ 30 ∷ []) keys
  cover (miss n (miss m (miss k none))) = miss k (miss m (miss n none))

  literal-ok : Γ ⊢ r ∶ annotation
  literal-ok = literal′ row (let′ (universe′ 1) (table′ row) (variable′ hereD)) expose cover
    (value carrier (variable′ (skipP hereP))
      (value method (lambda (variable′ (skipP hereP)) (variable′ (skipP (skipP hereP))) (variable′ hereP))
        (value item (variable′ hereP) complete)))

  receiver : Γ ⊢ r ∶ R
  receiver = convert literal-ok (table′ row) expose

  read : Γ ⊢ Get on 30 r ∶ Get on 10 r
  read = get′ row receiver (next (next head))

  at-projection : Γ ⊢ var 0 ∶ Get on 10 r
  at-projection = preserves read item

  at-carrier : Γ ⊢ var 0 ∶ var 1
  at-carrier = preserves (convert read (variable′ (skipP hereP))
    (raw (step (projectβ carrier (stayFields xs))))) item

  -- Passing the whole literal also substitutes it into the lambda result.
  result = Get on 10 (var 0)
  readItem = Lam R result (Get on 30 (var 0))
  function : Γ ⊢ readItem ∶ Pi R result
  function = lambda (table′ row) (get′ row (variable′ hereP) head)
                              (get′ row (variable′ hereP) (next (next head)))

  after-call : Γ ⊢ var 0 ∶ Get on 10 r
  after-call = preserves (betaTyped (param✓ (param✓ nil✓ (universe′ 0)) (variable′ hereP))
                         (apply′ function receiver)) item

  duplicate : ∀ {i} → Row on Γ (10 ∷ 10 ∷ [])
    (RCons on 10 (U 0) (RCons on 10 (var 0) (RNil on))) i → Empty
  duplicate (column (miss n _) _ _) = n refl

  -- The row type checks but no entry supplies the last key.
  missing : Entries on Γ (20 ∷ 10 ∷ []) (idA ▹ var 1 ▹ end) R → Empty
  missing (value _ _ (value _ _ (value (first () _) _ _)))
  missing (value _ _ (value _ _ (value (skip _ (first () _)) _ _)))
