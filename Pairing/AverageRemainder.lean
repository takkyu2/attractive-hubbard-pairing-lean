module

public import Pairing.AdjustedRead
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # The mesh error in a double time average -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Sweep
open GibbsTrace

variable {N : ℕ} {S W : Finset (Fin N)} {a b : ℝ}

theorem mesh_error (hN : 0 < N) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∑ i ∈ S, ∑ j ∈ W, (dt N*a + if i = j then b else 0) ≤ N*(a+b) := by
  have hu : 0 ≤ dt N := by unfold dt; positivity
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun _ _ _ => sum_nonneg fun _ _ => add_nonneg (mul_nonneg hu ha) (by split; exact hb; exact le_rfl))) ?_
  refine le_trans (sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (subset_univ W)
    (fun _ _ _ => add_nonneg (mul_nonneg hu ha) (by split; exact hb; exact le_rfl))) ?_
  simp only [sum_add_distrib,sum_const,sum_ite_eq,mem_univ,ite_true,card_univ,
    Fintype.card_fin,nsmul_eq_mul,dt,mul_inv_cancel_left₀ (by positivity : (N:ℝ) ≠ 0)]
  exact (mul_add _ _ _).symm.le

theorem average_bound (hN : 0 < N) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (F G : Fin N → Fin N → ℝ) (h : ∀ i ∈ S, ∀ j ∈ W, F i j ≤ G i j + dt N*a + if i = j then b else 0)
    (r : ℝ) : (dt N*r)^2 * ∑ i ∈ S, ∑ j ∈ W, F i j ≤
      (dt N*r)^2 * ∑ i ∈ S, ∑ j ∈ W, G i j + dt N * (r^2*(a+b)) := by
  have he : ∑ i ∈ S, ∑ j ∈ W, F i j ≤ (∑ i ∈ S, ∑ j ∈ W, G i j) + N*(a+b) := by
    refine le_trans ?_ (add_le_add le_rfl (mesh_error (S := S) (W := W) hN ha hb))
    simp only [← sum_add_distrib,← add_assoc]
    exact sum_le_sum fun i hi => sum_le_sum fun j hj => h i hi j hj
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq ?_
  rw [mul_add]
  congr 1
  unfold dt
  field_simp

end AH.Sweep
