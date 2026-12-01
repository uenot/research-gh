module Bisim where

open import Data.Nat using (ℕ; zero; suc)
open import Data.Fin using (Fin)
open import Data.String using (String; _≟_)

Op = String

data Type (n : ℕ) : Set
data Record (n : ℕ) : Set

data Type n where
  `_ : Fin n → Type n
  μ⟨_⟩ : Record (suc n) → Type n
  ⟨_⟩ : Record n → Type n

data Record n where
  ∅ : Record n
  _↦_::_ : Op → Type n → Record n → Record n

Ren : Nat → Nat → Set
Ren m n = ∀ {A} → Γ ∋ A → Δ ∋ A