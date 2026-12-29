module

public import Pairing.AxisSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The sampling identity gives admissible assignments on the full support -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Label
open Function QXY.Ray Quotas


variable {C E J Ω : Type} [Fintype C] [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → C} {η Z B H : ℝ} {m k : ℕ} {z : Bool}
  {μ : Mean Ω}

namespace Plan

variable {L : Plan u v p η J} {x : Ω → L.Out}

def valid (L : Plan u v p η J) (o : L.Out) :=
  fits u v p (L.d o.1) o.2.2.1 (shut (L.I o.1)) o.2.2.2 o.2.1

theorem none_invalid (L : Plan u v p η J) : L.full (fun o => bit (¬L.valid o)) = 0 := by
  refine sum_eq_zero fun j _ => ?_
  refine mul_eq_zero_of_right _ (sum_eq_zero fun r _ => sum_eq_zero fun a _ =>
    sum_eq_zero fun b _ => ?_)
  by_cases he : L.valid ⟨j,r,a,b⟩
  · exact mul_eq_zero_of_right _ (bit_false (not_not.mpr he))
  have hh : Opened a (shut (L.I j)) none := rfl
  rw [deal _ _ _ _ _ hh,bit_false (show ¬fits u v p (L.d j) a (shut (L.I j)) b r from he),
    mul_zero,zero_mul]

theorem Samples.valid (h : L.Samples μ x Z) (hz : 0 < Z) {o : Ω} (ho : prob μ o ≠ 0) :
    L.valid (x o) := by
  have he := h (fun o => bit (¬L.valid o))
  rw [none_invalid] at he
  by_contra ha
  have hh : prob μ o ≤ μ (fun z => bit (¬L.valid (x z))) :=
    μ.mono fun z => bit_mono fun hz => hz.symm ▸ ha
  exact ho (le_antisymm (hh.trans ((mul_eq_zero.mp he).resolve_left hz.ne').le)
    (prob_nn _ _))

end Plan
end AH.Label
