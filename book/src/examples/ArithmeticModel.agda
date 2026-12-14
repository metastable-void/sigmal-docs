{-# OPTIONS --safe --without-K --no-cumulativity --no-eta-equality #-}

module ArithmeticModel where

open import FunctionTerms
open import FunctionConversion using (U; _≈_; step; beta; stay; chain; keep; _▸_; done)
open import LocalDefinitions using (mapConversion; subConv)

-- Untyped interpretation for separation. The annotations play no role in beta.
fun : Term → Term
fun = Lam (U 0) (U 0)

apply4 : Term → Term → Term → Term → Term → Term
apply4 f a b c d = App (App (App (App f a) b) c) d

elim = fun (fun (fun (fun (App (App (App (var 0) (var 3)) (var 2)) (var 1)))))
base = fun (fun (fun (fun (var 1))))
next = fun (fun (fun (fun (fun (App (App (var 0) (var 3))
  (apply4 elim (var 2) (var 1) (var 0) (var 3)))))))
positive = fun (fun (fun (fun (fun (App (var 1) (var 3))))))
negative = fun (fun (fun (fun (fun (App (var 0) (var 3))))))

private
  β : ∀ {a t} → App (fun t) a ≈ (t [ a ])
  β {a} {t} = step (beta (stay t) (stay a))
  head : ∀ {f g x} → f ≈ g → App f x ≈ App g x
  head {x = x} = mapConversion (λ h → App h x) (λ p → keep (p ▸ stay x ▸ done))

  m = var 0
  a = var 1
  b = var 2
  k = var 3
  n = var 4

  choose : ∀ x → apply4 elim m a b x ≈ App (App (App x m) a) b
  choose x = chain (head (head (head β))) (chain (head (head β)) (chain (head β) β))

  initial : apply4 elim m a b (App base k) ≈ a
  initial = chain (choose (App base k))
    (chain (head (head (head β))) (chain (head (head β)) (chain (head β) β)))

  advance : apply4 elim m a b (App (App next k) n) ≈ App (App b n) (apply4 elim m a b n)
  advance = chain (choose (App (App next k) n)) (chain (head (head (head (head β))))
    (chain (head (head (head β))) (chain (head (head β)) (chain (head β) β))))

  plus : apply4 elim m a b (App (App positive k) n) ≈ App a n
  plus = chain (choose (App (App positive k) n)) (chain (head (head (head (head β))))
    (chain (head (head (head β))) (chain (head (head β)) (chain (head β) β))))

  minus : apply4 elim m a b (App (App negative k) n) ≈ App b n
  minus = chain (choose (App (App negative k) n)) (chain (head (head (head (head β))))
    (chain (head (head (head β))) (chain (head (head β)) (chain (head β) β))))

  args : Term → Term → Term → Term → Term → Sub
  args r z h brand p = consSub r (consSub z (consSub h (consSub brand (consSub p var))))

zeroRule : ∀ r z h brand → apply4 elim r z h (App base brand) ≈ z
zeroRule r z h brand = subConv (args r z h brand z) initial
nextRule : ∀ r z h brand p → apply4 elim r z h (App (App next brand) p) ≈ App (App h p) (apply4 elim r z h p)
nextRule r z h brand p = subConv (args r z h brand p) advance
posRule : ∀ r z h brand p → apply4 elim r z h (App (App positive brand) p) ≈ App z p
posRule r z h brand p = subConv (args r z h brand p) plus
negRule : ∀ r z h brand p → apply4 elim r z h (App (App negative brand) p) ≈ App h p
negRule r z h brand p = subConv (args r z h brand p) minus
