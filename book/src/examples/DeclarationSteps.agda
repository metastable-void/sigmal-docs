{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module DeclarationSteps where

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import RawTerms true
open import RawConversion true
open import DeclarationCode hiding (atom)
open import RawDefinitions true using (asRenaming)
open import RigidSubstitution using (RigidSub; bare; field′; pull; pullFields)

singleCode : ∀ {x y} → Code x y → Related (single x) (single y)
singleCode p zero = p
singleCode p (suc _) = index

pickCode : ∀ {ks k xs ys} (p : Select k ks) → Codes xs ys → Code (pick p xs) (pick p ys)
pickCode (first _ _) (t ∷′ ts) = t
pickCode (skip _ p) (_ ∷′ ts) = pickCode p ts

mutual
  forward : ∀ {t u a} → Code t a → t ⇒ u → Σ Term (λ b → Both (Code u b) (a ⇒ b))
  forward index atom = _ , both index atom
  forward (plain f h) (keep p) with children h p
  ... | _ , both g q = _ , both (plain f g) (keep q)
  forward (record′ d) p with row d p
  ... | _ , both e q = _ , both (record′ e) (keep (stay _ ▸ keep (stay _ ▸ q) ▸ done))
  forward (plain apply (plain function (_ ∷′ _ ∷′ t ∷′ empty) ∷′ x ∷′ empty)) (beta p q)
    with forward t p | forward x q
  ... | _ , both b s | _ , both y r =
    _ , both (Substitute.term (singleCode y) b) (beta s r)
  forward (plain bind (_ ∷′ x ∷′ t ∷′ empty)) (zeta p q)
    with forward x p | forward t q
  ... | _ , both y r | _ , both b s =
    _ , both (Substitute.term (singleCode y) b) (zeta r s)
  forward (plain read (plain value (_ ∷′ xs) ∷′ empty)) (projectβ p q)
    with children xs q
  ... | _ , both ys s = _ , both (pickCode p ys) (projectβ p s)

  children : ∀ {ds} {ts us xs : Fields ds} → Codes ts xs → ts ⇒ᶠ us →
             Σ (Fields ds) (λ ys → Both (Codes us ys) (xs ⇒ᶠ ys))
  children empty done = end , both empty done
  children (c ∷′ cs) (p ▸ ps) with forward c p | children cs ps
  ... | _ , both d q | _ , both ds qs = _ , both (d ∷′ ds) (q ▸ qs)

  row : ∀ {R S ks xs} → Table R ks xs → R ⇒ S →
        Σ (Fields (slots ks)) (λ ys → Both (Table S ks ys) (xs ⇒ᶠ ys))
  row blank (keep done) = end , both blank done
  row (add {k} n c d) (keep (p ▸ q ▸ done)) with forward c p | row d q
  ... | _ , both b s | _ , both e r = _ , both (add n b e)
    (renStep suc s ▸ subFieldsStep (pin k) (pin k) (λ _ → stay _) r)

pinRigid : ∀ k → RigidSub (pin k)
pinRigid k zero = bare
pinRigid k (suc zero) = field′
pinRigid k (suc (suc i)) = bare

unshift : ∀ {t u} → ren suc t ⇒ u → Σ Term (λ v → Both (t ⇒ v) (ren suc v ≡ u))
unshift {t} p with pull {σ = λ i → var (suc i)} t (λ _ → bare) (lift p)
  where
    lift : ∀ {u} → ren suc t ⇒ u → sub (λ i → var (suc i)) t ⇒ u
    lift q rewrite asRenaming suc t = q
... | v , both q h = v , both q (sym (asRenaming suc v) ∙ h)

mutual
  reflect : ∀ {t a b} → Code t a → a ⇒ b → Σ Term (λ u → Both (t ⇒ u) (Code u b))
  reflect index atom = _ , both atom index
  reflect (plain f h) (keep p) with reflectFields h p
  ... | _ , both q g = _ , both (keep q) (plain f g)
  reflect (record′ d) (keep (keep done ▸ keep (keep done ▸ p) ▸ done)) with reflectRow d p
  ... | _ , both q e = _ , both q (record′ e)
  reflect (plain apply (plain function (_ ∷′ _ ∷′ t ∷′ empty) ∷′ x ∷′ empty)) (beta p q)
    with reflect t p | reflect x q
  ... | _ , both s b | _ , both r y =
    _ , both (beta s r) (Substitute.term (singleCode y) b)
  reflect (plain bind (_ ∷′ x ∷′ t ∷′ empty)) (zeta p q)
    with reflect x p | reflect t q
  ... | _ , both r y | _ , both s b =
    _ , both (zeta r s) (Substitute.term (singleCode y) b)
  reflect (plain read (plain value (_ ∷′ xs) ∷′ empty)) (projectβ p q)
    with reflectFields xs q
  ... | _ , both s ys = _ , both (projectβ p s) (pickCode p ys)

  reflectFields : ∀ {ds} {ts xs ys : Fields ds} → Codes ts xs → xs ⇒ᶠ ys →
                  Σ (Fields ds) (λ us → Both (ts ⇒ᶠ us) (Codes us ys))
  reflectFields empty done = end , both done empty
  reflectFields (c ∷′ cs) (p ▸ ps) with reflect c p | reflectFields cs ps
  ... | _ , both q d | _ , both qs ds = _ , both (q ▸ qs) (d ∷′ ds)

  reflectRow : ∀ {R ks xs ys} → Table R ks xs → xs ⇒ᶠ ys →
               Σ Term (λ S → Both (R ⇒ S) (Table S ks ys))
  reflectRow blank done = _ , both (keep done) blank
  reflectRow (add {k} {a = a} {xs = xs} n c d) (p ▸ ps)
    with unshift {a} p | pullFields xs (pinRigid k) ps
  ... | _ , both q refl | _ , both qs refl with reflect c q | reflectRow d qs
  ...   | _ , both r b | _ , both rs e = _ , both (keep (r ▸ rs ▸ done)) (add n b e)
