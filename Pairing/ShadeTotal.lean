module

public import Pairing.ContactUpper
public import Pairing.HeatCloud
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Spatial sum and height of the moving heat profile -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {r s : Dir I → ℝ} {t q σ T : ℝ}
variable {p : I → ℝ} {v : I → ℤ}

local notation "d₁" => Fintype.card I

def scaleCost (I : Type) [Fintype I] :=
  (256:ℝ)^Fintype.card I * Real.exp (3*(Fintype.card I:ℝ))

theorem scaleCost_pos (I : Type) [Fintype I] : 0 < scaleCost I := by
  unfold scaleCost; positivity

omit [NeZero L] in
theorem shade_nn (p : I → ℝ) (t : ℝ) (x : X) : 0 ≤ shade g p t x := by
  unfold shade; positivity

omit [NeZero L] in
theorem shade_height (p : I → ℝ) (t : ℝ) (x : X) :
    shade g p t x ≤ scaleCost I / Real.sqrt t ^ d₁ := by
  rw [shade,scaleCost,div_pow,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul
    (pow_le_pow_left₀ (by norm_num) (by norm_num) d₁)
    (Real.exp_le_exp.mpr (sub_le_self _ (by positivity)))
    (Real.exp_pos _).le (by positivity)) (by positivity)

omit [NeZero L] in
theorem shade_cloud (p : I → ℝ) (ht : 0 < t) (x : X) :
    shade g p t x = scaleCost I *
      cloud g (1/Real.sqrt t) (project g (rounded p t)) x := by
  rw [shade,scaleCost,cloud,show (256:ℝ) = 64*4 by norm_num,Real.exp_sub,
    neg_mul,Real.exp_neg,one_div,inv_mul_eq_div,div_inv_eq_mul,div_pow,mul_pow,mul_pow]
  have hs := Real.sqrt_pos.mpr ht
  field_simp

theorem shade_total [Fintype X] (p : I → ℝ) (ht : 1 ≤ t) (y : X) :
    ∑ x, shade g p t (x+y) ≤ scaleCost I := by
  have ht' := zero_lt_one.trans_le ht
  have he : 1/Real.sqrt t ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact (Real.sqrt_one.ge.trans (Real.sqrt_le_sqrt ht))
  refine (Equiv.sum_comp (Equiv.addRight y) (shade g p t)).le.trans ?_
  simp_rw [shade_cloud g p ht']
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (scaleCost_pos I).le (cloud_total g (by positivity) he _)

end AH.Census.Group.Heat.Motion
