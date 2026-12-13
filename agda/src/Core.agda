{-# OPTIONS --without-K --safe #-}

--------------------------------------------------------------------------------
-- Core.agda: Constructive Dependent Type Theory Foundations (--without-K --safe)
-- Zero postulates, zero external library dependencies.
--------------------------------------------------------------------------------

module Core where

open import Agda.Primitive public using (Level; lzero; lsuc; _⊔_)

-- Empty type (Falsehood)
data ⊥ : Set where

⊥-elim : ∀ {ℓ} {A : Set ℓ} → ⊥ → A
⊥-elim ()

-- Unit type (Truth)
record ⊤ : Set where
  constructor tt

-- Constructive Negation
¬_ : ∀ {ℓ} → Set ℓ → Set ℓ
¬ A = A → ⊥

-- Sigma & Cartesian Product
record Σ {ℓ₁ ℓ₂} (A : Set ℓ₁) (B : A → Set ℓ₂) : Set (ℓ₁ ⊔ ℓ₂) where
  constructor _,_
  field
    fst : A
    snd : B fst
open Σ public

_×_ : ∀ {ℓ₁ ℓ₂} → Set ℓ₁ → Set ℓ₂ → Set (ℓ₁ ⊔ ℓ₂)
A × B = Σ A (λ _ → B)
infixr 4 _,_
infixr 2 _×_

-- Coproduct (Disjunction)
data _⊎_ {ℓ₁ ℓ₂} (A : Set ℓ₁) (B : Set ℓ₂) : Set (ℓ₁ ⊔ ℓ₂) where
  inj₁ : A → A ⊎ B
  inj₂ : B → A ⊎ B
infixr 1 _⊎_

-- Logical Equivalence (Bi-implication)
record _⇔_ {ℓ₁ ℓ₂} (A : Set ℓ₁) (B : Set ℓ₂) : Set (ℓ₁ ⊔ ℓ₂) where
  constructor mk⇔
  field
    to   : A → B
    from : B → A
open _⇔_ public
infix 0 _⇔_

-- Intensional Identity Type
data _≡_ {ℓ} {A : Set ℓ} (x : A) : A → Set ℓ where
  refl : x ≡ x
infix 4 _≡_

sym : ∀ {ℓ} {A : Set ℓ} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {ℓ} {A : Set ℓ} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ {ℓ₁ ℓ₂} {A : Set ℓ₁} {B : Set ℓ₂} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

subst : ∀ {ℓ₁ ℓ₂} {A : Set ℓ₁} (P : A → Set ℓ₂) {x y : A} → x ≡ y → P x → P y
subst P refl px = px

-- Booleans for concrete two-chart open covers
data Bool : Set where
  false : Bool
  true  : Bool
