{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module RecordTyping where

open import Agda.Builtin.Bool using (true)
open import RawTerms true
open import RawConversion true
open import RawDefinitions true
open import RawTyping true

open import RawProjection true public
open import RawPreservation true using (preserve; preserveSteps; Reduce; asEquation; letR; annotationR;
                                       entryR; pastEntry; atEntry; receiverR; projectR)

module Example where
  -- A : U 0, x : A. Declare Carrier, transform, item. Supply them in reverse.
  Γ = param (param nil (U 0)) (var 0)
  valid : Valid Γ
  valid = param✓ (param✓ nil✓ (universe′ 0)) (variable′ hereP)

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
  after-call = preserveSteps valid (apply′ function receiver)
    (beta (stay _) (stay _) then projectβ item (stayFields xs) then stop)

  -- Reducing the last written entry changes both later declaration types.
  alias = Let (U 0) (var 1) (var 0)
  before = Rec on keys annotation (var 0 ▹ idA ▹ alias ▹ end)
  start : Γ ⊢ before ∶ R
  start = convert (literal′ row (let′ (universe′ 1) (table′ row) (variable′ hereD)) expose cover
    (value carrier a (value method m (value item (convert (variable′ hereP) a eq) complete))))
    (table′ row) expose
    where
      a : Γ ⊢ alias ∶ U 0
      a = let′ (universe′ 0) (variable′ (skipP hereP)) (variable′ hereD)
      eq : In (env Γ) (var 1) alias
      eq = reverse (asEquation letR)
      m : Γ ⊢ idA ∶ Pi alias (ren suc alias)
      m = convert (lambda (variable′ (skipP hereP)) (variable′ (skipP (skipP hereP))) (variable′ hereP))
        (product a (renameTyped weakenP a)) (localPi eq (renameIn suc (λ p → unfold (pastVar p)) eq))

  change : Reduce (env Γ) before r
  change = entryR (pastEntry (pastEntry (atEntry letR)))

  after-entry : Γ ⊢ Get on 30 r ∶ Get on 10 before
  after-entry = preserve valid (get′ row start (next (next head))) (receiverR change)

  after-lookup : Γ ⊢ var 0 ∶ Get on 10 before
  after-lookup = preserve valid after-entry (projectR item)

  after-annotation : Γ ⊢ Rec on keys R xs ∶ annotation
  after-annotation = preserve valid literal-ok (annotationR letR)

  duplicate : ∀ {i} → Row on Γ (10 ∷ 10 ∷ [])
    (RCons on 10 (U 0) (RCons on 10 (var 0) (RNil on))) i → Empty
  duplicate (column (miss n _) _ _) = n refl

  -- The row type checks but no entry supplies the last key.
  missing : Entries on Γ (20 ∷ 10 ∷ []) (idA ▹ var 1 ▹ end) R → Empty
  missing (value _ _ (value _ _ (value (first () _) _ _)))
  missing (value _ _ (value _ _ (value (skip _ (first () _)) _ _)))
