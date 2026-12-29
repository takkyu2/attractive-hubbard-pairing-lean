module

public import Pairing.FibreSample
public import Pairing.FibreWeight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform conditional event bounds pass through exterior and assignment sampling -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre
open Function Label Roll QXY.Ray

variable {I Y A C E Ω J : Type} [Fintype I] [Fintype Y] [Fintype C] [Fintype E]
  {u v : E → C} {p : Bool → C} {d : Y → C}
  {K : I → Y → Option Bool → ℝ} {G : I → C → Prop}
  {D : ℕ} {α η Z : ℝ}

namespace Mix
variable [Fintype J] (M : Mix u v p η J)

variable {μ : Mean Ω} {x : Ω → M.plan.Out}

def inside (j : J) (r : (M.part j).Perm) (t : (M.part j).Table) (z : (M.part j).Flags) :
    M.plan.In := ⟨⟨j,(M.part j).idx (line r (shut _)) t z⟩,r⟩

theorem law_of (h : M.plan.Samples μ x Z) (A : M.plan.In → Prop) :
    Z * μ (fun o => bit (A (M.plan.before (x o)))) =
      ∑ j, M.weight j * ∑ r, (M.part j).toll r (fun t z => A (M.inside j r t z)) :=
  (h.ground (fun y => bit (A y))).trans (M.exterior _)

theorem partition (h : M.plan.Samples μ x Z) :
    ∑ j, M.weight j * ∑ r, (M.part j).norm r = Z :=
  (M.closed (fun _ _ _ => 1)).symm.trans h.base

theorem risk (h : M.plan.Samples μ x Z) (hz : 0 < Z) (A : M.plan.In → Prop) {q : ℝ}
    (hb : ∀ j r, (M.part j).toll r (fun t z => A (M.inside j r t z)) ≤
      (M.part j).norm r * q) :
    μ (fun o => bit (A (M.plan.before (x o)))) ≤ q := by
  apply le_of_mul_le_mul_left _ hz
  rw [M.law_of h A,← M.partition h,sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [mul_assoc,sum_mul]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => hb j r) (M.nn _)

end Mix
end AH.Fibre
