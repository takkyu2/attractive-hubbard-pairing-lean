module

public import Pairing.HazeLeash
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite tie-breaking for the determinant expansion, including repeated centers -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre
open Function Label Roll QXY.Ray Veil

variable {C E J Ω : Type} [Fintype C] [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → C} {η Z q δ c H a : ℝ} {k l : ℕ}
  {d : C → C → ℕ} {μ : Mean Ω}

namespace Ranking
variable {I : Type} [Fintype I] {f : I → ℕ} {i j : I}

def rank (i : I) := ((Fintype.equivFin I) i).val
def level (f : I → ℕ) (i : I) := f i * Fintype.card I + rank i

theorem inject : Injective (rank : I → ℕ) :=
  fun _ _ he => (Fintype.equivFin I).injective (Fin.ext he)

theorem earlier (h : f i < f j) : level f i < level f j := by
  have ht := Nat.mul_le_mul_right (Fintype.card I) (show f i+1 ≤ f j from h)
  rw [Nat.add_mul,one_mul] at ht
  exact lt_of_lt_of_le (Nat.add_lt_add_left (Fin.isLt _) _) (ht.trans (Nat.le_add_right ..))

theorem lower (h : level f i ≤ level f j) : f i ≤ f j :=
  le_of_not_gt fun he => (earlier he).not_ge h

theorem unique (f : I → ℕ) : Injective (level f) := by
  intro i j he
  have hh := le_antisymm (lower he.le) (lower he.ge)
  rw [level,level,hh] at he
  exact inject (Nat.add_left_cancel he)

end Ranking
end AH.Fibre
