{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module CodeReflection where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawTerms true
open import RawConversion true
open import RawDefinitions true using (asRenaming)
open import DeclarationCode
open import DeclarationSteps using (singleCode; pickCode; pinRigid)
open import RigidSubstitution using (Rigid; RigidSub; bare; field′; lift)
open import RecordAccessibility using (SN)
open import WellFounded using (intro)

-- Pinning a field cannot create a new redex. In particular the
-- replacement for a variable can never act as a lambda or literal.
stable : ∀ {t u} → Rigid t → One t u → Empty
stable field′ (inside (here ()))

-- When a variable heads an application, only the argument can step.
operand : ∀ {f a u} → Rigid f → One (App f a) u → Σ Term (λ b → Both (One a b) (App f b ≡ u))
operand h (inside (here p)) with stable h p
... | ()
operand h (inside (later (here p))) = _ , both p refl
operand () contractApp

unread : ∀ {r u k} → Rigid r → One (Get on k r) u → Empty
unread h (inside (here p)) = stable h p
unread () (contractGet _)

mutual
  pull : ∀ {σ u} t → RigidSub σ → One (sub σ t) u →
         Σ Term (λ v → Both (One t v) (sub σ v ≡ u))
  pull (var i) h p with stable (h i) p
  ... | ()
  pull (App (var i) a) h p with operand (h i) p
  ... | _ , both q refl with pull a h q
  ...   | _ , both r refl = _ , both (inside (later (here r))) refl
  pull {σ} (App (Lam A B t) a) h contractApp = _ , both contractApp (subSingle σ t a)
  pull {σ} (Let A v t) h contractLet = _ , both contractLet (subSingle σ t v)
  pull (Get on k (var i)) h p with unread (h i) p
  ... | ()
  pull {σ} (Get on k (Rec on ks R xs)) h (contractGet p) = _ , both (contractGet p) (pickWalk terms σ p xs refl)
  pull (node f xs) h (inside p) with pullFields xs h p
  ... | _ , both q refl = _ , both (inside q) refl

  pullFields : ∀ {σ ds} {ys : Fields ds} xs → RigidSub σ → OneField (subFields σ xs) ys →
               Σ (Fields ds) (λ zs → Both (OneField xs zs) (subFields σ zs ≡ ys))
  pullFields (_▹_ {d} x xs) h (here p) with pull x (lift d h) p
  ... | _ , both q refl = _ , both (here q) refl
  pullFields (x ▹ xs) h (later p) with pullFields xs h p
  ... | _ , both q refl = _ , both (later q) refl

unshift : ∀ {t u} → One (ren suc t) u → Σ Term (λ v → Both (One t v) (ren suc v ≡ u))
unshift {t} p with pull {σ = λ i → var (suc i)} t (λ _ → bare) (unrenamed p)
  where
    unrenamed : ∀ {u} → One (ren suc t) u → One (sub (λ i → var (suc i)) t) u
    unrenamed q rewrite asRenaming suc t = q
... | v , both q e = v , both q (sym (asRenaming suc v) ∙ e)

mutual
  reflect : ∀ {t a b} → Code t a → One a b → Σ Term (λ u → Both (One t u) (Code u b))
  reflect (plain f h) (inside p) with positions h p
  ... | _ , both q g = _ , both (inside q) (plain f g)
  reflect (record′ d) (inside (here (inside ())))
  reflect (record′ d) (inside (later (here (inside (here (inside ()))))))
  reflect (record′ d) (inside (later (here (inside (later p))))) with fieldTypes d p
  ... | _ , both q e = _ , both q (record′ e)
  reflect (plain apply (plain function (_ ∷′ _ ∷′ t ∷′ empty) ∷′ x ∷′ empty)) contractApp =
    _ , both contractApp (Substitute.term (singleCode x) t)
  reflect (plain bind (_ ∷′ v ∷′ t ∷′ empty)) contractLet =
    _ , both contractLet (Substitute.term (singleCode v) t)
  reflect (plain read (plain value (_ ∷′ xs) ∷′ empty)) (contractGet p) =
    _ , both (contractGet p) (pickCode p xs)

  positions : ∀ {ds} {ts xs ys : Fields ds} → Codes ts xs → OneField xs ys →
              Σ (Fields ds) (λ us → Both (OneField ts us) (Codes us ys))
  positions (c ∷′ cs) (here p) with reflect c p
  ... | _ , both q d = _ , both (here q) (d ∷′ cs)
  positions (c ∷′ cs) (later p) with positions cs p
  ... | _ , both q ds = _ , both (later q) (c ∷′ ds)

  fieldTypes : ∀ {R ks xs ys} → Table R ks xs → OneField xs ys →
               Σ Term (λ S → Both (One R S) (Table S ks ys))
  fieldTypes (add {a = a} n c d) (here p) with unshift {a} p
  ... | _ , both q refl with reflect c q
  ...   | _ , both r b = _ , both (inside (here r)) (add n b d)
  fieldTypes (add {k} {xs = xs} n c d) (later p) with pullFields xs (pinRigid k) p
  ... | _ , both q refl with fieldTypes d q
  ...   | _ , both r e = _ , both (inside (later (here r))) (add n c e)

transfer : ∀ {t a} → Code t a → SN t → SN a
transfer {t} c (intro _ h) = intro _ λ _ p → descend (reflect c p)
  where
    descend : ∀ {b} → Σ Term (λ u → Both (One t u) (Code u b)) → SN b
    descend (_ , both q d) = transfer d (h _ q)

open import CodeTermination using (ClosedCodes; module Test)
open import InitializerBudget using (Closed)
open import Agda.Builtin.Sigma using (fst)

fromSource : Closed SN → ClosedCodes
fromSource h p c = transfer c (h p)

roundTrip : fst (reflect Test.before (inside (later (here (inside (later (later (here contractLet)))))))) ≡ Test.S
roundTrip = refl
