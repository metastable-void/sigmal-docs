{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module NestedExamples where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (_,_)
open import RawTerms true
open import RawTyping true using (Context; nil; param)
open import RawConversion true using (U)
open import RawChecking true using (yes; no; incomplete)
open import RecordChecking using (module Run)
open import NestedConversion using (module Compare)
open import CompareDeclarations using (Verdict; invalid; same; different; pending)
open CompareDeclarations.Cases using (original; swapped; wrong; Γ; left; right; row; bad; shorter)

-- Check each input independently before asking for raw conversion.
test : Nat → Context → Term → Term → Verdict
test b Δ t u with Run.validateContext b Δ
... | no _ = invalid
... | incomplete _ = pending
... | yes g with Run.infer b g t
...   | no _ = invalid
...   | incomplete _ = pending
...   | yes (_ , x) with Run.infer b g u
...     | no _ = invalid
...     | incomplete _ = pending
...     | yes (_ , y) with Compare.check g x y b
...       | yes _ = same
...       | no _ = different
...       | incomplete _ = pending

box : Term → Term
box R = RCons on 5 R (RCons on 6 (Get on 0 (var 0)) (RNil on))

-- The package stores X and Y and a function X → Y. The item has type package.X.
inside : test 0 nil (box original) (box swapped) ≡ same
inside = refl
domain : test 0 nil (Pi (box original) (U 0)) (Pi (box swapped) (U 0)) ≡ same
domain = refl
wrong-arrow : test 0 nil (box original) (box wrong) ≡ different
wrong-arrow = refl
missing : test 0 nil (box original) (box shorter) ≡ different
missing = refl
unknown-key : test 0 nil (box original) (box (RNil on)) ≡ invalid
unknown-key = refl

under : Term → Term
under R = Pi (U 0) (RCons on 1 (ren suc R) (RNil on))

under-binder : test 0 Γ (under left) (under right) ≡ pending
under-binder = refl
erased-dependency : test 1 Γ (under left) (under right) ≡ same
erased-dependency = refl
still-dependent : test 1 Γ (under (row 0 1 (var 2))) (under (row 1 0 (var 2))) ≡ different
still-dependent = refl
discarded-error : test 1 Γ (under left) (under bad) ≡ invalid
discarded-error = refl

-- A and B are distinct opaque types, f : A → B.
Δ = param (param (param nil (U 0)) (U 0)) (Pi (var 1) (var 1))
direct = Rec on (0 ∷ 1 ∷ 2 ∷ []) original (var 2 ▹ var 1 ▹ var 0 ▹ end)
reordered = Rec on (2 ∷ 1 ∷ 0 ∷ []) swapped (var 0 ▹ var 1 ▹ var 2 ▹ end)

literal-order : test 0 Δ direct reordered ≡ same
literal-order = refl
projection : test 1 Δ (Get on 2 reordered) (var 0) ≡ same
projection = refl

-- Field 0 occurs at both levels. Only the first two rows use the
-- outer field as the type of the inner field 1.
wrap : Term → Term
wrap R = RCons on 0 (U 0) (RCons on 1 R (RNil on))

before = wrap (RCons on 1 (var 0) (RCons on 0 (U 0) (RNil on)))
after = wrap (RCons on 0 (U 0) (RCons on 1 (var 1) (RNil on)))
captured = wrap (RCons on 0 (U 0) (RCons on 1 (var 0) (RNil on)))

same-receiver : test 0 nil before after ≡ same
same-receiver = refl
wrong-receiver : test 0 nil before captured ≡ different
wrong-receiver = refl

-- Both literals store X and x : X. Their annotations differ on an
-- arbitrary receiver whose first field need not equal X.
Ξ = param (param nil (U 0)) (var 0)
pair : Term → Term
pair A = Rec on (0 ∷ 1 ∷ []) (RCons on 0 (U 0) (RCons on 1 A (RNil on))) (var 1 ▹ var 0 ▹ end)

annotations : test 0 Ξ (pair (var 0)) (pair (var 2)) ≡ different
annotations = refl
separate-heads : test 0 nil (RNil on) (Rec on [] (RNil on) end) ≡ different
separate-heads = refl

hidden = Let (U 1) (box original) (var 0)
needs-reduction : test 0 nil hidden (box swapped) ≡ pending
needs-reduction = refl
exposed : test 1 nil hidden (box swapped) ≡ same
exposed = refl

-- Return the package's map, with result type r.X → r.Y.
method = Pi (Get on 0 (var 0)) (Get on 1 (var 1))
extract : Term → Term
extract R = Lam R method (Get on 2 (var 0))

functions : test 0 nil (extract original) (extract swapped) ≡ same
functions = refl
both-projections : test 1 Δ (method [ direct ]) (method [ reordered ]) ≡ pending
both-projections = refl
results : test 2 Δ (method [ direct ]) (method [ reordered ]) ≡ same
results = refl
arrows : test 2 Δ (method [ reordered ]) (Pi (var 2) (var 2)) ≡ same
arrows = refl
opposite : test 2 Δ (method [ reordered ]) (Pi (var 1) (var 3)) ≡ different
opposite = refl
applications : test 2 Δ (App (extract original) direct) (App (extract swapped) reordered) ≡ same
applications = refl

-- Independent validation still uses the fixed-order typing rules.
crossed : test 2 Δ (App (extract original) reordered) (var 0) ≡ invalid
crossed = refl

same-entries = Rec on (2 ∷ 1 ∷ 0 ∷ []) original (var 0 ▹ var 1 ▹ var 2 ▹ end)
reannotated : test 2 Δ (App (extract original) same-entries) (var 0) ≡ same
reannotated = refl
