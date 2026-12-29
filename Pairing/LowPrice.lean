module

public import Pairing.LabelOpen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A simultaneous Chernoff bound for mutually exclusive requests on each row -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Label.Low
open Function QXY.Ray


variable {I L : Type} [Fintype I] [Fintype L] {S : Finset L} {Q : L → ℝ}
  {F : I → L → ℝ} {K : I → ℝ} {G : I → L → Prop} {η m B T : ℝ}

omit [Fintype I] in
theorem discount (hp : ∀ x, 0 ≤ Q x) (hq : ∑ x, Q x ≤ m) (S : Finset L) :
    ∑ x, Q x * Real.exp (-bit (x ∈ S)) ≤ m - (∑ x ∈ S, Q x)/2 := by
  have hh : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  have he (x) (_ : x ∈ (univ : Finset L)) :
      Q x * Real.exp (-bit (x ∈ S)) ≤ Q x - (if x ∈ S then Q x else 0)/2 := by
    by_cases h : x ∈ S
    · rw [ite_eq_left h,bit_true h]
      linarith [mul_le_mul_of_nonneg_left hh (hp x)]
    rw [ite_eq_right h,bit_false h,neg_zero,Real.exp_zero,mul_one,zero_div,sub_zero]
  refine (sum_le_sum he).trans ?_
  simp only [sum_sub_distrib,div_eq_mul_inv,← sum_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
  linarith

omit [Fintype I] in
theorem row (hp : ∀ x, 0 ≤ Q x) (hq : ∑ x, Q x ≤ m)
    (g : L → Prop) (hb : ∀ x ∈ S, g x → η * m ≤ Q x) :
    ∑ x, Q x * Real.exp (-bit (x ∈ S)) ≤
      m * Real.exp (-(η/2) * ∑ x ∈ S, bit (g x)) := by
  have hm : 0 ≤ m := (sum_nonneg fun _ _ => hp _).trans hq
  have he (x) (hx : x ∈ S) : η * m * bit (g x) ≤ Q x := by
    by_cases h : g x
    · rw [bit_true h,mul_one]; exact hb x hx h
    rw [bit_false h,mul_zero]; exact hp x
  have hh := sum_le_sum he
  rw [← mul_sum] at hh
  refine (discount hp hq S).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hm)
  linarith

end AH.Label.Low
