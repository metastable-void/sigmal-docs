{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module TypedExchange where

open import Agda.Builtin.Bool using (true)
open import RawTerms true
open import RawConversion true
open import RawDefinitions true
open import RawTyping true
open import RawPreservation true
open import RawExchange true using (Across; leaf; node′; exchange; Pairs; _∥_; Permutes; invert)
                             renaming (nil to end′)

-- Decompose the simultaneous exchanges used in the confluence proof.
within : ∀ {A B : Set} {R : A → A → Set} {S : B → B → Set}
         (f : A → B) → (∀ {a b} → R a b → S (f a) (f b)) →
         ∀ {a b} → Path R a b → Path S (f a) (f b)
within f lift stop = stop
within f lift (p then ps) = lift p then within f lift ps

mutual
  sequence : ∀ {Γ t u} → Across t u → Path (Move Γ rearrange) t u
  sequence leaf = stop
  sequence (node′ {universe _} end′) = stop
  sequence (node′ {constant _} end′) = stop
  sequence (node′ {rowEnd _} end′) = stop
  sequence (node′ {pi} (a ∥ b ∥ end′)) =
    append (within (λ x → Pi x _) piDomain (sequence a)) (within (Pi _) piResult (sequence b))
  sequence (node′ {lam} (a ∥ b ∥ t ∥ end′)) =
    append (within (λ x → Lam x _ _) lamDomain (sequence a))
      (append (within (λ y → Lam _ y _) lamResult (sequence b)) (within (Lam _ _) lamBody (sequence t)))
  sequence (node′ {app} (f ∥ x ∥ end′)) =
    append (within (λ y → App y _) function (sequence f)) (within (App _) operand (sequence x))
  sequence (node′ {def} (a ∥ v ∥ t ∥ end′)) =
    append (within (λ x → Let x _ _) letType (sequence a))
      (append (within (λ y → Let _ y _) letValue (sequence v)) (within (Let _ _) insideLet (sequence t)))
  sequence (node′ {rowField e k} (a ∥ b ∥ end′)) =
    append (within (λ x → RCons e k x _) columnR (sequence a))
           (within (RCons e k _) tailR (sequence b))
  sequence (node′ {project e k} (r ∥ end′)) = within (Get e k) receiverR (sequence r)
  sequence (node′ {literal e ks} (a ∥ xs)) =
    append (within (λ x → Rec e ks x _) annotationR (sequence a))
           (within (Rec e ks _) entryR (entries ks xs))
  sequence (exchange {e} {js} s a xs) =
    append (within (λ x → Rec e js x _) annotationR (sequence a))
      (append (within (Rec e js _) entryR (entries js xs)) (swapR s then stop))

  entries : ∀ {Γ} ks {xs ys : Fields (slots ks)} → Pairs xs ys → Path (Change Γ rearrange ks) xs ys
  entries [] end′ = stop
  entries (_ ∷ ks) (x ∥ xs) =
    append (within (λ y → y ▹ _) atEntry (sequence x)) (within (_ ▹_) pastEntry (entries ks xs))

preservePath : ∀ {Γ t u A} → Valid Γ → Γ ⊢ t ∶ A → Path (Move (env Γ) rearrange) t u → Γ ⊢ u ∶ A
preservePath g t stop = t
preservePath g t (p then ps) = preservePath g (preserve g t p) ps

exchangeTyped : ∀ {Γ t u A} → Valid Γ → Γ ⊢ t ∶ A → Permutes t u → Γ ⊢ u ∶ A
exchangeTyped g t stop = t
exchangeTyped g t (p then ps) = exchangeTyped g (preservePath g t (sequence p)) ps

module Example where
  import RawExchange true as X
  open import RecordTyping using ()
  open RecordTyping.Example using
    (Γ; valid; r; keys; annotation; idA; xs; read; R; row; receiver; at-projection)

  r′ = Rec on (30 ∷ 10 ∷ 20 ∷ []) annotation (var 0 ▹ var 1 ▹ idA ▹ end)
  change : Across r r′
  change = exchange (X.after (X.adjacent (λ ()))) (X.unchanged annotation) (X.unchanged-fields xs)

  path : Permutes (Get on 30 r) (Get on 30 r′)
  path = node′ (change ∥ end′) then stop

  read′ : Γ ⊢ Get on 30 r′ ∶ Get on 10 r
  read′ = exchangeTyped valid read path

  restored : Γ ⊢ Get on 30 r ∶ Get on 10 r
  restored = exchangeTyped valid read′ (invert path)

  -- The item in the literal refers to the bound argument.
  one-type = param nil (U 0)
  old : one-type ⊢ Lam (var 0) (Get on 10 r) (var 0) ∶ Pi (var 0) (Get on 10 r)
  old = lambda (variable′ hereP) (get′ row receiver head) at-projection

  under-binder : one-type ⊢ Lam (var 0) (Get on 10 r′) (var 0) ∶ Pi (var 0) (Get on 10 r)
  under-binder = exchangeTyped (param✓ nil✓ (universe′ 0)) old
    (node′ (leaf ∥ node′ (change ∥ end′) ∥ leaf ∥ end′) then stop)

  under-let : Γ ⊢ Let R r′ (Get on 30 (var 0)) ∶ Get on 10 r
  under-let = exchangeTyped valid
    (let′ (table′ row) receiver (get′ row (variable′ hereD) (next (next head))))
    (node′ (X.unchanged R ∥ change ∥ X.unchanged (Get on 30 (var 0)) ∥ end′) then stop)
