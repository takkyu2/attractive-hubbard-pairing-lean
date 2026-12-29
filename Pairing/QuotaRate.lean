module

public import Pairing.QuotaSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exterior truncation by the ratio of the reverse mass to the closed mass -/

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

def rate (P : Book u v p J) (A : J → Prop) (j : J) :=
  if A j ∧ P.size (some false) j ≤ 8*P.size none j then (P.size none j)⁻¹ else 0

variable (P A)

omit [Fintype J] in
theorem rate_nn (j : J) : 0 ≤ P.rate A j := by
  unfold rate; split
  · exact inv_nonneg.mpr (P.size_nn ..)
  exact le_rfl

omit [Fintype J] in
theorem rate_base (j : J) : P.size none j * P.rate A j ≤ bit (A j) := by
  rw [rate]
  split
  next hh =>
    rw [bit_true hh.1]
    rcases (P.size_nn none j).eq_or_lt with he|hp
    · simp [← he]
    rw [mul_inv_cancel₀ hp.ne']
  rw [mul_zero]
  exact bit_nn _

omit [Fintype J] in
theorem rate_reverse (j : J) : P.rate A j * P.size (some false) j ≤ 8 := by
  by_cases h : A j ∧ P.size (some false) j ≤ 8*P.size none j
  · apply (mul_le_mul_of_nonneg_left h.2 (P.rate_nn ..)).trans
    have he := (P.rate_base A j).trans (bit_le _)
    linarith
  simp [rate,h]

omit [Fintype J] in
theorem rate_loss (j : J) :
    P.size none j ≤ P.size none j * (P.rate A j * P.size none j) +
      P.size none j * bit (¬A j) + P.size (some false) j * bit (A j) / 8 := by
  by_cases h : A j
  · rw [bit_true h,bit_false (not_not.mpr h),mul_one,mul_zero,add_zero]
    rcases (P.size_nn none j).eq_or_lt with he|hp
    · rw [← he,zero_mul,zero_add]
      exact div_nonneg (P.size_nn ..) (by norm_num)
    unfold rate
    split
    · rw [inv_mul_cancel₀ hp.ne',mul_one]
      exact le_add_of_nonneg_right (div_nonneg (P.size_nn ..) (by norm_num))
    next h' => simp only [h,true_and,not_le] at h'; linarith
  simp [rate,h,bit]

end Book
end AH.Quotas
