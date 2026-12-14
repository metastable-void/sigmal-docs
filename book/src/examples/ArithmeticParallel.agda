{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ArithmeticParallel where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Nat using (_+_)
open import RawTerms true
open import RawConversion true using (Join; meet)
open import ArithmeticContexts using (below; module Closure)

-- Index the two rigid heads separately so the proof can compare
-- overlapping steps without comparing their equality witnesses.
cancel : ∀ k {i j l} → l ≡ k + i → l ≡ k + j → i ≡ j
cancel zero p q = sym p ∙ q
cancel (suc k) p q = cancel k refl (inject (sym p ∙ q))
  where
    inject : ∀ {i j} → suc i ≡ suc j → i ≡ j
    inject refl = refl

run : Nat → Term → Term → Term → Term → Term
run i m z h x = App (App (App (App (var i) m) z) h) x

tag : Nat → Term → Term → Term
tag i b n = App (App (var i) b) n

module Steps (Rule : Term → Term → Set) where
  open Closure Rule

  -- A root may contract only when the original equations already justify
  -- both sides. A brand, a motive or a method can reduce independently.
  mutual
    data Step (k : Nat) : Term → Term → Set where
      atom : ∀ {i} → Step k (var i) (var i)
      keep : ∀ {f ts us} → Children k ts us → Step k (node f ts) (node f us)
      initial : ∀ {i j m z h b m′ z′ h′ b′} → i ≡ k + 9 → j ≡ k + 11 →
        Via k (run i m z h (App (var j) b)) z →
        Step k m m′ → Step k z z′ → Step k h h′ → Step k b b′ →
        Step k (run i m z h (App (var j) b)) z′
      advance : ∀ {i j m z h b n m′ z′ h′ b′ n′} → i ≡ k + 9 → j ≡ k + 10 →
        Via k (run i m z h (tag j b n)) (App (App h n) (run i m z h n)) →
        Step k m m′ → Step k z z′ → Step k h h′ → Step k b b′ → Step k n n′ →
        Step k (run i m z h (tag j b n)) (App (App h′ n′) (run i m′ z′ h′ n′))
      plus : ∀ {i j m z h b n m′ z′ h′ b′ n′} → i ≡ k + 5 → j ≡ k + 7 →
        Via k (run i m z h (tag j b n)) (App z n) →
        Step k m m′ → Step k z z′ → Step k h h′ → Step k b b′ → Step k n n′ →
        Step k (run i m z h (tag j b n)) (App z′ n′)
      minus : ∀ {i j m z h b n m′ z′ h′ b′ n′} → i ≡ k + 5 → j ≡ k + 6 →
        Via k (run i m z h (tag j b n)) (App h n) →
        Step k m m′ → Step k z z′ → Step k h h′ → Step k b b′ → Step k n n′ →
        Step k (run i m z h (tag j b n)) (App h′ n′)

    data Children (k : Nat) : ∀ {ds} → Fields ds → Fields ds → Set where
      done : Children k end end
      _▸_ : ∀ {d ds t u} {ts us : Fields ds} → Step (below d k) t u → Children k ts us →
            Children k (_▹_ {d} t ts) (u ▹ us)

  infixr 8 _▸_
  pattern ap f a = keep (f ▸ a ▸ done)
  pattern call m z h x = ap (ap (ap (ap atom m) z) h) x
  pattern payload b n = ap (ap atom b) n

  mutual
    stay : ∀ {k} t → Step k t t
    stay (var _) = atom
    stay (node _ ts) = keep (stayAll ts)

    stayAll : ∀ {k ds} (ts : Fields ds) → Children k ts ts
    stayAll end = done
    stayAll (_ ▹ ts) = stay _ ▸ stayAll ts

  infixl 9 _·_
  _·_ = application
  same : ∀ {k t} → Via k t t
  same = exact refl

  mutual
    sound : ∀ {k t u} → Step k t u → Via k t u
    sound atom = same
    sound (keep ps) = node′ (soundAll ps)
    sound (initial _ _ e m z h b) = chain e (sound z)
    sound (advance _ _ e m z h b n) =
      chain e (sound h · sound n · (same · sound m · sound z · sound h · sound n))
    sound (plus _ _ e m z h b n) = chain e (sound z · sound n)
    sound (minus _ _ e m z h b n) = chain e (sound h · sound n)

    soundAll : ∀ {k ds} {ts us : Fields ds} → Children k ts us → Rows k ts us
    soundAll done = empty
    soundAll (p ▸ ps) = more (sound p) (soundAll ps)

  -- Change the arguments of a certified equation on both sides.
  residual : ∀ {k t u v w} → Via k t u → Via k t v → Via k u w → Via k v w
  residual e p q = chain (back p) (chain e q)

  mutual
    diamond : ∀ {k t u v} → Step k t u → Step k t v → Join (Step k) u v
    diamond atom atom = meet _ atom atom
    diamond (keep ps) (keep qs) with diamondAll ps qs
    ... | meet _ p q = meet _ (keep p) (keep q)
    diamond (initial _ _ _ _ z _ _) (initial _ _ _ _ z′ _ _) = diamond z z′
    diamond (initial i j e m z h b) (call m′ z′ h′ (ap atom b′))
      with diamond m m′ | diamond z z′ | diamond h h′ | diamond b b′
    ... | meet _ m₁ m₂ | meet _ z₁ z₂ | meet _ h₁ h₂ | meet _ b₁ b₂ =
      meet _ z₁
             (initial i j (residual e (sound (call m′ z′ h′ (ap atom b′))) (sound z′)) m₂ z₂ h₂ b₂)
    diamond (call m z h (ap atom b)) (initial i′ j′ e′ m′ z′ h′ b′)
      with diamond m m′ | diamond z z′ | diamond h h′ | diamond b b′
    ... | meet _ m₁ m₂ | meet _ z₁ z₂ | meet _ h₁ h₂ | meet _ b₁ b₂ =
      meet _ (initial i′ j′ (residual e′ (sound (call m z h (ap atom b))) (sound z)) m₁ z₁ h₁ b₁)
             z₂
    diamond (advance _ _ _ m z h _ n) (advance _ _ _ m′ z′ h′ _ n′)
      with diamond m m′ | diamond z z′ | diamond h h′ | diamond n n′
    ... | meet _ m₁ m₂ | meet _ z₁ z₂ | meet _ h₁ h₂ | meet _ n₁ n₂ =
      meet _ (ap (ap h₁ n₁) (call m₁ z₁ h₁ n₁))
             (ap (ap h₂ n₂) (call m₂ z₂ h₂ n₂))
    diamond (advance i j e m z h b n) (call m′ z′ h′ (payload b′ n′))
      with diamond m m′ | diamond z z′ | diamond h h′ | diamond b b′ | diamond n n′
    ... | meet _ m₁ m₂ | meet _ z₁ z₂ | meet _ h₁ h₂ | meet _ b₁ b₂ | meet _ n₁ n₂ =
      meet _ (ap (ap h₁ n₁) (call m₁ z₁ h₁ n₁))
             (advance i j (residual e (sound (call m′ z′ h′ (payload b′ n′))) (sound (ap (ap h′ n′) (call m′ z′ h′ n′)))) m₂ z₂ h₂ b₂ n₂)
    diamond (call m z h (payload b n)) (advance i′ j′ e′ m′ z′ h′ b′ n′)
      with diamond m m′ | diamond z z′ | diamond h h′ | diamond b b′ | diamond n n′
    ... | meet _ m₁ m₂ | meet _ z₁ z₂ | meet _ h₁ h₂ | meet _ b₁ b₂ | meet _ n₁ n₂ =
      meet _ (advance i′ j′ (residual e′ (sound (call m z h (payload b n))) (sound (ap (ap h n) (call m z h n)))) m₁ z₁ h₁ b₁ n₁)
             (ap (ap h₂ n₂) (call m₂ z₂ h₂ n₂))
    diamond (plus _ _ _ _ z _ _ n) (plus _ _ _ _ z′ _ _ n′)
      with diamond z z′ | diamond n n′
    ... | meet _ z₁ z₂ | meet _ n₁ n₂ =
      meet _ (ap z₁ n₁)
             (ap z₂ n₂)
    diamond (plus i j e m z h b n) (call m′ z′ h′ (payload b′ n′))
      with diamond m m′ | diamond z z′ | diamond h h′ | diamond b b′ | diamond n n′
    ... | meet _ m₁ m₂ | meet _ z₁ z₂ | meet _ h₁ h₂ | meet _ b₁ b₂ | meet _ n₁ n₂ =
      meet _ (ap z₁ n₁)
             (plus i j (residual e (sound (call m′ z′ h′ (payload b′ n′))) (sound (ap z′ n′))) m₂ z₂ h₂ b₂ n₂)
    diamond (call m z h (payload b n)) (plus i′ j′ e′ m′ z′ h′ b′ n′)
      with diamond m m′ | diamond z z′ | diamond h h′ | diamond b b′ | diamond n n′
    ... | meet _ m₁ m₂ | meet _ z₁ z₂ | meet _ h₁ h₂ | meet _ b₁ b₂ | meet _ n₁ n₂ =
      meet _ (plus i′ j′ (residual e′ (sound (call m z h (payload b n))) (sound (ap z n))) m₁ z₁ h₁ b₁ n₁)
             (ap z₂ n₂)
    diamond (minus _ _ _ _ _ h _ n) (minus _ _ _ _ _ h′ _ n′)
      with diamond h h′ | diamond n n′
    ... | meet _ h₁ h₂ | meet _ n₁ n₂ =
      meet _ (ap h₁ n₁)
             (ap h₂ n₂)
    diamond (minus i j e m z h b n) (call m′ z′ h′ (payload b′ n′))
      with diamond m m′ | diamond z z′ | diamond h h′ | diamond b b′ | diamond n n′
    ... | meet _ m₁ m₂ | meet _ z₁ z₂ | meet _ h₁ h₂ | meet _ b₁ b₂ | meet _ n₁ n₂ =
      meet _ (ap h₁ n₁)
             (minus i j (residual e (sound (call m′ z′ h′ (payload b′ n′))) (sound (ap h′ n′))) m₂ z₂ h₂ b₂ n₂)
    diamond (call m z h (payload b n)) (minus i′ j′ e′ m′ z′ h′ b′ n′)
      with diamond m m′ | diamond z z′ | diamond h h′ | diamond b b′ | diamond n n′
    ... | meet _ m₁ m₂ | meet _ z₁ z₂ | meet _ h₁ h₂ | meet _ b₁ b₂ | meet _ n₁ n₂ =
      meet _ (minus i′ j′ (residual e′ (sound (call m z h (payload b n))) (sound (ap h n))) m₁ z₁ h₁ b₁ n₁)
             (ap h₂ n₂)
    diamond {k} (advance _ j _ _ _ _ _ _) (plus _ l _ _ _ _ _ _) with cancel k j l
    ... | ()
    diamond {k} (advance _ j _ _ _ _ _ _) (minus _ l _ _ _ _ _ _) with cancel k j l
    ... | ()
    diamond {k} (plus _ j _ _ _ _ _ _) (advance _ l _ _ _ _ _ _) with cancel k j l
    ... | ()
    diamond {k} (plus _ j _ _ _ _ _ _) (minus _ l _ _ _ _ _ _) with cancel k j l
    ... | ()
    diamond {k} (minus _ j _ _ _ _ _ _) (advance _ l _ _ _ _ _ _) with cancel k j l
    ... | ()
    diamond {k} (minus _ j _ _ _ _ _ _) (plus _ l _ _ _ _ _ _) with cancel k j l
    ... | ()

    diamondAll : ∀ {k ds} {ts us vs : Fields ds} → Children k ts us → Children k ts vs → Join (Children k) us vs
    diamondAll done done = meet _ done done
    diamondAll (p ▸ ps) (q ▸ qs) with diamond p q | diamondAll ps qs
    ... | meet _ l r | meet _ ls rs = meet _ (l ▸ ls) (r ▸ rs)
