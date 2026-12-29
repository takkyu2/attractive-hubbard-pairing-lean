module

public import Pairing.SafeRows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The loss in the quadratic clock comparison still pays half the mismatch rate -/

@[expose] public section
noncomputable section
namespace AH.Census

theorem no_pin_cost {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x)^2 / (1/(1+x)) ≤ 1-x+x^2 := by
  have he : 1+x ≤ Real.exp x := by rw [add_comm]; exact Real.add_one_le_exp _
  have h := mul_le_mul_of_nonneg_left he (Real.exp_pos (-x)).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
  rw [div_div_eq_mul_div,div_one,pow_two,mul_assoc]
  refine (mul_le_of_le_one_right (Real.exp_pos _).le h).trans ?_
  apply le_of_mul_le_mul_right _ (show 0 < 1+x by positivity)
  exact h.trans (by nlinarith only [show 0 ≤ x^3 by positivity])

theorem pin_cost {l u a : ℝ} (ha : 0 < a) (hu : 0 < u) {x : ℝ} :
    (l*(u*a))^2 / (u*a/(1+x)) = (l^2*(1+x))*(u*a) := by
  rw [div_div_eq_mul_div]
  field_simp

theorem stay_cost {x y z l : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (he : x = y+z)
    (hl : 1 ≤ l) (hl' : l ≤ 2) (hx : x ≤ l-1) :
    Real.exp (-x)^2 / (1/(1+x)) + l^2*(1+x)*y ≤ (1+4*(l-1)*x-z/2)^2 := by
  have hx' := he.symm ▸ add_nonneg hy hz
  have hl3 : l^2*(1+x) ≤ 1 + 7*(l-1) := by
    have hh : l^2+l+1 ≤ 7 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg l),
      mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hl)]
  apply le_trans (add_le_add (no_pin_cost hx') (mul_le_mul_of_nonneg_right hl3 hy))
  have he' : (1-x+x^2)+(1+7*(l-1))*y ≤ 1 + 2*(4*(l-1)*x-z/2) := by
    nlinarith only [he,mul_le_mul_of_nonneg_left hx hx',
      mul_le_mul_of_nonneg_left (show y ≤ x by linarith) (sub_nonneg.mpr hl)]
  exact he'.trans (by nlinarith only [sq_nonneg (4*(l-1)*x-z/2)])

end AH.Census
