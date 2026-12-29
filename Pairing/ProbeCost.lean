module

public import Pairing.GroupCost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A probe for time collars and for the number of changes on any one small interval -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records

variable {n : ℕ} (S A D : Finset (Coord n)) {r : ℝ}

def peak (A D : Finset (Coord n)) (r : ℝ) (i : Coord n) :=
  if i ∈ A then r else if i ∈ D then Real.sqrt r else 2

theorem sqrt_bounds (hr : 4 ≤ r) : 2 ≤ Real.sqrt r ∧ Real.sqrt r ≤ r := by
  have h : 2 ≤ Real.sqrt r := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  exact ⟨h,by nlinarith [Real.sq_sqrt (show 0 ≤ r by linarith)]⟩

theorem peak_lb (hr : 4 ≤ r) (i : Coord n) : 2 ≤ peak A D r i := by
  unfold peak; split_ifs <;> linarith [(sqrt_bounds hr).1]

theorem peak_hit (hr : 4 ≤ r) {i : Coord n} (hi : i ∈ D) : Real.sqrt r ≤ peak A D r i := by
  rw [peak,ite_eq_left hi]
  split
  · exact (sqrt_bounds hr).2
  exact le_rfl

theorem peak_power {τ : ℝ} (hτ : 0 ≤ τ) (hr : 4 ≤ r) :
    power S τ (peak A D r) ≤
      4 * duration S τ + r^2*duration (S ∩ A) τ + r*duration (S ∩ D) τ := by
  have he (i) : (peak A D r i)^2 ≤
      4 + (if i ∈ A then r^2 else 0) + (if i ∈ D then r else 0) := by
    unfold peak
    split_ifs <;> first | linarith [sq_nonneg r] | linarith [Real.sq_sqrt (show 0 ≤ r by linarith)]
  rw [power]
  apply le_trans (mul_le_mul_of_nonneg_right (sum_le_sum (s := S) (fun i _ => he i))
    (by unfold dt; positivity))
  simp only [sum_add_distrib,sum_ite_mem,sum_const,nsmul_eq_mul,duration]
  exact le_of_eq (by ring)

end AH.Census.Group
