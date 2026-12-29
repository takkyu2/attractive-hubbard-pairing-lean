module

public import Pairing.Touch
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A linear bound on the number of jumps near unmatched sites -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census

variable {X I J : Type} [Fintype X] [Fintype J] [AddCommGroup X] [Fintype I]
  (e : J ↪ X) (δ : I → X) (z : Fock J)

def overlap (a b : Arc X I) :=
  incidence δ (dst δ b) a + incidence δ (src δ b) a

def exposure (a : Arc X I) : ℝ :=
  ∑ j ∈ odd z, ∑ b, incidence δ (e j) b * overlap δ a b

omit [Fintype X] [Fintype I] in
theorem overlap_nn (a b : Arc X I) : 0 ≤ overlap δ a b :=
  add_nonneg (incidence_nn ..) (incidence_nn ..)

theorem exposure_nn (a : Arc X I) : 0 ≤ exposure e δ z a :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (incidence_nn ..) (overlap_nn ..)

theorem exposed {a : Arc X I} (h : adjacent e δ z a) : 1 ≤ exposure e δ z a := by
  obtain ⟨j,hj,b,hb,ht⟩ := h
  have he : 1 ≤ overlap δ a b := by
    rcases ht with h|h
    · exact (touch_rate δ h).trans (le_add_of_nonneg_right (incidence_nn ..))
    exact (touch_rate δ h).trans (le_add_of_nonneg_left (incidence_nn ..))
  exact (one_le_mul_of_one_le_of_one_le (touch_rate δ hb) he).trans
    ((single_le_sum (fun c _ => mul_nonneg (incidence_nn δ (e j) c) (overlap_nn δ a c)) (mem_univ b)).trans
    (single_le_sum (fun k _ => sum_nonneg (s := univ) fun c _ => mul_nonneg (incidence_nn δ (e k) c) (overlap_nn δ a c)) hj))

theorem total_exposure :
    ∑ a, exposure e δ z a = 32*(Fintype.card I:ℝ)^2*(odd z).card := by
  unfold exposure
  rw [sum_comm]
  have he (j : J) : ∑ a, ∑ b, incidence δ (e j) b * overlap δ a b = 32*(Fintype.card I:ℝ)^2 := by
    rw [sum_comm]
    simp only [← Finset.mul_sum,overlap,sum_add_distrib,incidence_mass,← Finset.sum_mul]
    ring
  simp only [he,sum_const,nsmul_eq_mul]
  ring

end AH.Census
