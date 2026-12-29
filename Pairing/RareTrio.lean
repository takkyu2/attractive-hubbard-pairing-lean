module

public import Pairing.RareThree
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Three sets of bad locations on one realization -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Veil
open Function QXY.Ray

variable {C Ω Λ : Type} {μ : Mean Ω} {ν : Mean Λ} {d : C → C → ℕ}
    {P Q : Ω → C → Prop} {r k : ℕ} {a p q : ℝ} {S : Finset C}

variable {X Y Z : Ω → Finset C}
local notation "𝔸₀" => (tighten (tighten p))

def trioSet (X Y Z : Ω → Finset C) (o : Ω) := X o ∪ Y o ∪ Z o

theorem trio_out {o : Ω} {c : C} :
    c ∉ trioSet X Y Z o ↔ c ∉ X o ∧ c ∉ Y o ∧ c ∉ Z o := by
  simp [trioSet]

theorem Rare.trio (hx : Rare μ d X 𝔸₀) (hy : Rare μ d Y 𝔸₀) (hz : Rare μ d Z 𝔸₀)
    (hp : 0 ≤ p) : Rare μ d (trioSet X Y Z) p := by
  apply ((hx.union hy (sq_nonneg _)).union (hz.union hz (sq_nonneg _)) hp).down
  intro T
  simp [trioSet]

end AH.Veil
