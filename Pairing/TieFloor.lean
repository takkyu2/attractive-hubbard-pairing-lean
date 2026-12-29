module

public import Pairing.TieFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Support, normalization and the binomial central range of the usable currents -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Tie
open Function

variable {I Y C E : Type} [Fintype I] [Fintype Y] [Fintype C] [Fintype E]
  {l l' : I → C} {b : Y → C}

variable (u v : E → C) (p : Bool → C) (n : E → ℕ) (b : Y → C)

theorem coeff_nn (k : ℕ) (j : ℤ) : 0 ≤ coeff k j := by
  unfold coeff
  split <;> positivity

theorem coeff_pos (k : ℕ) (j : ℤ) : 0 < coeff k j ↔ 0 ≤ j ∧ j ≤ k := by
  by_cases h : 0 ≤ j
  · rw [coeff,ite_eq_left h,Nat.cast_pos]
    exact ⟨fun hh => ⟨h,le_of_not_gt fun hj => hh.ne'
      (Nat.choose_eq_zero_of_lt (by omega))⟩,fun hh => Nat.choose_pos (by omega)⟩
  simp [coeff,h]

theorem within (t : E → ℤ) : t ∈ base n ↔ ∀ e, 0 ≤ t e ∧ t e ≤ n e := by
  refine ⟨fun ht => ?_,fun ht => ?_⟩
  · obtain ⟨w,_,rfl⟩ := mem_image.mp ht
    exact bound n w
  by_contra hn
  have hp := prod_pos (s := univ) (fun e _ => (coeff_pos (n e) (t e)).mpr (ht e))
  rw [← multiplicity] at hp
  exact hp.ne' (sum_eq_zero fun w _ => ite_eq_right (fun he =>
    hn (mem_image.mpr ⟨w,mem_univ _,he⟩)))

theorem binomial_mass :
    (∑ t ∈ base n, ∏ e, coeff (n e) (t e)) = ∏ e, (2:ℝ)^(n e) := by
  have ht := collect n (fun _ => 1)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at ht
  rw [← ht]
  simp [Choices,Fintype.card_pi]

theorem weight_nn (D : C → ℝ) (t : E → ℤ) : 0 ≤ weight u v n D t := by
  unfold weight
  split
  · exact prod_nonneg fun _ _ => coeff_nn ..
  rfl

end AH.Tie
