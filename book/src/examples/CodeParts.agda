{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module CodeParts where

open import Agda.Builtin.Bool using (true)
open import RawTerms true
open import RawConversion true using (U; Select; pick; first; skip; stop; _then_)
open import RawExchange true using (leaf; node′; exchange; _∥_; nil; Permutes)

-- Keep only the components needed to recover an assigned type.
data Parts : Term → Term → Set where
  variable′ : ∀ {i} → Parts (var i) (var i)
  sort : ∀ {i} → Parts (U i) (U i)
  rigid : ∀ {i} → Parts (node (constant i) end) (node (constant i) end)
  product : ∀ {A B C D} → Permutes A C → Permutes B D → Parts (Pi A B) (Pi C D)
  function : ∀ {A B C D t u} → Permutes A C → Permutes B D →
             Parts (Lam A B t) (Lam C D u)
  call : ∀ {f g t u} → Permutes f g → Permutes t u → Parts (App f t) (App g u)
  local : ∀ {A B t u v w} → Permutes A B → Permutes v w → Permutes t u →
          Parts (Let A v t) (Let B w u)
  read : ∀ {k t u} → Permutes t u → Parts (Get on k t) (Get on k u)
  annotated : ∀ {ks ls R S xs ys} → Permutes R S →
              Parts (Rec on ks R xs) (Rec on ls S ys)
  blank : Parts (RNil on) (RNil on)
  column : ∀ {k A B C D} → Permutes B D → Parts (RCons on k A B) (RCons on k C D)

parts : ∀ {a b} → Permutes a b → Parts a b
parts {var i} stop = variable′
parts {U i} stop = sort
parts {node (constant _) end} stop = rigid
parts {Pi _ _} stop = product stop stop
parts {Lam _ _ _} stop = function stop stop
parts {App _ _} stop = call stop stop
parts {Let _ _ _} stop = local stop stop stop
parts {Get on _ _} stop = read stop
parts {Rec on _ _ _} stop = annotated stop
parts {RNil on} stop = blank
parts {RCons on _ _ _} stop = column stop
parts (leaf then ps) = parts ps
parts (node′ {universe _} nil then ps) = parts ps
parts (node′ {constant _} nil then ps) = parts ps
parts (node′ {rowEnd on} nil then ps) = parts ps
parts (node′ {pi} (a ∥ b ∥ nil) then ps) with parts ps
... | product p q = product (a then p) (b then q)
parts (node′ {lam} (a ∥ b ∥ _ ∥ nil) then ps) with parts ps
... | function p q = function (a then p) (b then q)
parts (node′ {app} (a ∥ b ∥ nil) then ps) with parts ps
... | call p q = call (a then p) (b then q)
parts (node′ {def} (a ∥ b ∥ c ∥ nil) then ps) with parts ps
... | local p q r = local (a then p) (b then q) (c then r)
parts (node′ {project on _} (a ∥ nil) then ps) with parts ps
... | read p = read (a then p)
parts (node′ {literal on _} (a ∥ _) then ps) with parts ps
... | annotated p = annotated (a then p)
parts (exchange {on} _ a _ then ps) with parts ps
... | annotated p = annotated (a then p)
parts (node′ {rowField on _} (_ ∥ b ∥ nil) then ps) with parts ps
... | column q = column (b then q)

-- A field selected from the table is a subterm of the code, even
-- when substituting earlier projections enlarged its source type.
data Member (a : Term) : ∀ {ds} → Fields ds → Set where
  here : ∀ {d ds} {xs : Fields ds} → Member a (_▹_ {d} a xs)
  later : ∀ {d ds t} {xs : Fields ds} → Member a xs → Member a (_▹_ {d} t xs)

atKey : ∀ {ks k} (p : Select k ks) xs → Member (pick p xs) xs
atKey (first _ _) (_ ▹ _) = here
atKey (skip _ p) (_ ▹ xs) = later (atKey p xs)

data Tree : Term → Set where
  atom : ∀ {i} → Tree (var i)
  children : ∀ {f xs} → (∀ {a} → Member a xs → Tree a) → Tree (node f xs)

mutual
  tree : ∀ t → Tree t
  tree (var _) = atom
  tree (node _ xs) = children (below xs)

  below : ∀ {ds a} (xs : Fields ds) → Member a xs → Tree a
  below (x ▹ _) here = tree x
  below (_ ▹ xs) (later p) = below xs p
