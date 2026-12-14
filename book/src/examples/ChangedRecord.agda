{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ChangedRecord where

open import Agda.Builtin.Bool using (true)
open import RawTerms true
open import RawConversion true using (none; miss; first; skip; U; Empty)
open import RawTyping true using (Covers; head; next; param; env; hereP; skipP; renameTyped; weakenP)
import ArithmeticFunctions as L
open import ArithmeticScope using (module With)
open import ArithmeticSubstitution using (module Under)
open import ArithmeticVariables using (module Payload)
open import ArithmeticBinders using (module Extended)
open Extended using (Replacement; module Replacement; unchanged)
import ArithmeticRows as Rows
import ArithmeticUniqueness as Types
import ArithmeticProducts as Products
open import ChangedBinding using (old; reduce; module Alias; module Annotations)

open With L.Law using (module J; copy; Compare)
open Payload using (Δ; carrier; succ)
open Replacement using (equation; preserves)
module Here = Rows.Extended.At 1 Δ refl (Under.known L.Law Payload.context)

-- Key 0 is count. Key 1 is proof. The literal lists proof first.
claim = App (App (App (var 5) (ren suc carrier)) (var 0)) (var 0)
table = RCons on 0 carrier (RCons on 1 claim (RNil on))
fields = 1 ∷ 0 ∷ []
proof = App (App (var 3) carrier) old
packet : Term → Term
packet m = Rec on fields table (proof ▹ m ▹ end)

valid : param Δ carrier J.⊢ claim ∶ U 0
valid = J.apply′ (J.apply′ (J.apply′ (J.variable′ (skipP (skipP (skipP (skipP (skipP hereP))))))
  (copy (renameTyped weakenP Alias.number))) (J.variable′ hereP)) (J.variable′ hereP)

shape : J.Row on Δ (0 ∷ 1 ∷ []) table 0
shape = J.column (miss (λ ()) none) (copy Alias.number) (J.column none valid J.emptyRow)

covers : Covers (0 ∷ 1 ∷ []) fields
covers (miss a (miss b none)) = miss b (miss a none)

before : Δ J.⊢ packet old ∶ table
before = J.literal′ shape (J.table′ shape) (equation (unchanged {Γ = Δ})) covers
  (J.value (skip (λ ()) (first refl none)) (copy Alias.value)
    (J.value (first refl (miss (λ ()) none)) Payload.before J.complete))

change : Replacement Δ (packet old) (packet succ)
change = Here.recordStep unchanged (Here.add unchanged (Here.add reduce Here.finish))

after : Δ J.⊢ packet succ ∶ table
after = preserves change before

-- The result type still refers to the count of the old receiver.
result = claim [ Get on 0 (packet old) ]
projected : Δ J.⊢ Get on 1 (packet succ) ∶ result
projected = preserves (Here.receiver change) (J.get′ shape before (next head))

-- Direct lookup substitutes the new projection. Uniqueness connects
-- that result to the type recovered by preservation.
current = claim [ Get on 0 (packet succ) ]
lookup : Δ J.⊢ Get on 1 (packet succ) ∶ current
lookup = J.get′ shape after (next head)

agreement : Compare (env Δ) result current
agreement = Types.Extended.unique 1 refl projected lookup

computed : Δ J.⊢ proof ∶ result
computed = preserves (Here.projectEntry (first refl (miss (λ ()) none))) projected

-- The first field is a proof. Its type appears again in the second field,
-- where the endpoints both refer to that first proof.
module Declaration where
  open Payload using (original)
  open Annotations using (updated; goal)
  same = App (App (App (var 5) (ren suc original)) (var 0)) (var 0)
  schema : Term → Term
  schema T = RCons on 0 T (RCons on 1 same (RNil on))

  formed : param Δ original J.⊢ same ∶ U 0
  formed = J.apply′ (J.apply′ (J.apply′ (J.variable′ (skipP (skipP (skipP (skipP (skipP hereP))))))
    (copy (renameTyped weakenP Annotations.valid))) (J.variable′ hereP)) (J.variable′ hereP)

  row : J.Row on Δ (0 ∷ 1 ∷ []) (schema original) 0
  row = J.column (miss (λ ()) none) (copy Annotations.valid) (J.column none formed J.emptyRow)

  update : Replacement Δ (schema original) (schema updated)
  update = Here.declaration (Rows.Extended.revise goal Rows.Extended.fixed)

  checked : Δ J.⊢ schema updated ∶ U 0
  checked = preserves update (J.table′ row)

  wrongLevel : Δ J.⊢ schema updated ∶ U 1 → Empty
  wrongLevel other = impossible (Products.Extended.levels 1 Δ refl (Types.Extended.unique 1 refl checked other))
    where
      impossible : 0 ≡ 1 → Empty
      impossible ()
