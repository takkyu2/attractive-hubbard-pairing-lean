module

public import Pairing.QuotaRate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transferring tests to a new draw, leaving additional witnesses at their original values -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Quotas
open Function QXY.Ray


variable {C E J Ω : Type} [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → C} {j : J} {s : Option Bool} {Z : ℝ}
  {μ : Mean Ω} {idx : Ω → J} {curr : Ω → E → ℤ}

namespace Book
variable {P : Book u v p J} {A : J → Prop}

namespace Observed
variable (h : P.Observed μ idx curr Z)
include h

theorem marginal (f : J → ℝ) :
    Z * μ (fun o => f (idx o)) = ∑ j, P.fee j * P.size none j * f j :=
  (h (fun j _ => f j)).trans (P.sum_const none f)

theorem retained (hz : 0 < Z) (hm : P.made A false ≤ Z)
    (ha : μ (fun o => bit (¬A (idx o))) ≤ 1/4) :
    1/2 ≤ μ (fun o => P.rate A (idx o) * P.size none (idx o)) := by
  let g := fun j => P.rate A j * P.size none j
  have he (j : J) (_ : j ∈ univ) :
      P.fee j * P.size none j * 1 ≤ P.fee j * P.size none j * g j +
        P.fee j * P.size none j * bit (¬A j) +
        (P.fee j * P.size (some false) j * bit (A j)) * (1/8) := by
    unfold g
    linarith [mul_le_mul_of_nonneg_left (P.rate_loss A j) (P.nn j)]
  have hh := sum_le_sum he
  rw [sum_add_distrib,sum_add_distrib,← h.marginal g,
    ← h.marginal (fun j => bit (¬A j)),← h.marginal (fun _ => 1),μ.const,← sum_mul,
    ← P.sum_const (some false) (fun j => bit (A j))] at hh
  unfold made at hm
  apply le_of_mul_le_mul_left _ hz
  change Z * (1/2) ≤ Z * μ (fun o => g (idx o))
  linarith [mul_le_mul_of_nonneg_left ha hz.le]

theorem redraw (s : Option Bool) (F : J → (E → ℤ) → ℝ)
    (hf : ∀ j t, 0 ≤ F j t) :
    Z * μ (fun o => P.rate A (idx o) * P.part s (idx o) (F (idx o))) ≤
      P.sum s (fun j t => F j t * bit (A j)) := by
  rw [h.marginal (fun j => P.rate A j * P.part s j (F j))]
  refine sum_le_sum fun j _ => ?_
  have he : P.part s j (fun t => F j t * bit (A j)) = P.part s j (F j) * bit (A j) := by
    simp only [part,sum_mul,mul_assoc]
  rw [he,mul_assoc,← mul_assoc (P.size none j),mul_comm (P.part s j (F j))]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (P.rate_base A j) (P.part_nn (hf j))) (P.nn j)

end Observed
end Book
end AH.Quotas
