{-# OPTIONS --without-K --safe #-}

--------------------------------------------------------------------------------
-- Bridge_DoubleNegation.agda: Phase-Transition Bridge (Step 4 <-> Steps 5-7)
-- Historical Lineage: Kurt Gödel & Gerhard Gentzen (1933),
--                     F. William Lawvere & Myles Tierney (1972: Sh_¬¬(P) Forcing Topos)
--
-- Formalizes the Double-Negation Modality J(A) = ¬¬A in safe constructive Agda,
-- proving all three Lawvere-Tierney Topology axioms (inflation, idempotence/monad
-- multiplication, and finite-product preservation) plus Glivenko's double-negated
-- Excluded Middle ¬¬(A ⊎ ¬ A) that bridges constructive sheaf sites to classical
-- Cohen forcing extensions.
--------------------------------------------------------------------------------

module Bridge_DoubleNegation where

open import Core

-- The Lawvere-Tierney Double-Negation Operator J(A) = ¬¬A
J : ∀ {ℓ} → Set ℓ → Set ℓ
J A = ¬ (¬ A)

-- [Theorem 4B.1]: Unit / Inflation Law (η : A → J A)
-- Every discrete constructive state embeds into the double-negation phase.
J-unit : ∀ {ℓ} {A : Set ℓ} → A → J A
J-unit a ¬a = ¬a a

-- Functoriality of J: (A → B) → (J A → J B)
J-map : ∀ {ℓ₁ ℓ₂} {A : Set ℓ₁} {B : Set ℓ₂} → (A → B) → J A → J B
J-map f ¬¬a ¬b = ¬¬a (λ a → ¬b (f a))

-- [Theorem 4B.2]: Triple-Negation Collapse (¬¬¬A ⇔ ¬A)
-- Constructive stabilization: iterating negation beyond order 2 collapses to order 1.
triple-negation-collapse : ∀ {ℓ} {A : Set ℓ} → (¬ (J A)) ⇔ (¬ A)
triple-negation-collapse = record
  { to   = λ ¬¬¬a a → ¬¬¬a (J-unit a)
  ; from = λ ¬a ¬¬a → ¬¬a ¬a
  }

-- [Theorem 4B.3]: Modal Idempotence / Monad Multiplication (J (J A) ⇔ J A)
-- Proves J ∘ J ⇔ J: once a proposition enters the ¬¬-forcing phase, further
-- application of the modality reaches a strict logical fixed point.
J-idempotent : ∀ {ℓ} {A : Set ℓ} → J (J A) ⇔ J A
J-idempotent = record
  { to   = λ ¬¬¬¬a ¬a → ¬¬¬¬a (λ ¬¬a → ¬¬a ¬a)
  ; from = J-unit
  }

-- [Theorem 4B.4]: Finite-Limit / Product Preservation (J (A × B) ⇔ J A × J B)
-- The third defining axiom of a Lawvere-Tierney topology j on an elementary topos,
-- ensuring Sh_¬¬(P) forms a valid subtopos modeling classical set theory.
J-preserves-product : ∀ {ℓ₁ ℓ₂} {A : Set ℓ₁} {B : Set ℓ₂}
                    → J (A × B) ⇔ (J A × J B)
J-preserves-product = record
  { to   = λ ¬¬ab → (J-map fst ¬¬ab , J-map snd ¬¬ab)
  ; from = λ { (¬¬a , ¬¬b) ¬ab → ¬¬a (λ a → ¬¬b (λ b → ¬ab (a , b))) }
  }

-- [Theorem 4B.5]: Glivenko's Theorem / Double-Negated Excluded Middle
-- While discrete constructive logic cannot decide (A ⊎ ¬ A) across an uncountable
-- continuum, its J-sheafification J (A ⊎ ¬ A) holds unconditionally!
J-excluded-middle : ∀ {ℓ} {A : Set ℓ} → J (A ⊎ (¬ A))
J-excluded-middle ¬lem = ¬lem (inj₂ (λ a → ¬lem (inj₁ a)))
