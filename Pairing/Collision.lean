module

public import Pairing.BernoulliSites
public import Pairing.EulerWire
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Forbidding simultaneous clock rings costs a factor that tends to one -/

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
namespace AH.Renewal

theorem exp_ratio {y : ℝ} (hy : 0 ≤ y) :
    Real.exp y ≤ Real.exp (y^2)*(1+y) := by
  rw [← div_le_iff₀' (Real.exp_pos _),← Real.exp_sub,← neg_sub,Real.exp_neg,
    inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y^2-y))
    (show 0 ≤ 1+y by positivity)
  nlinarith only [hh,show 0 ≤ y^3 by positivity]

theorem multiplier_bound (J : Type) [Fintype J] {x : ℝ} (hx : 0 ≤ x) :
    multiplier J x ≤ Real.exp ((2*x*Fintype.card J)^2) := by
  rw [multiplier,div_le_iff₀ (by positivity)]
  apply le_trans _ (exp_ratio (by positivity : 0 ≤ 2*x*Fintype.card J))
  rw [mul_comm (2*x),Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) _

theorem eventual_multiplier (J : Type) [Fintype J] {a : ℝ} (ha : 0 ≤ a) :
    ∀ᶠ N in atTop, ∀ m : ℕ, m ≤ N → multiplier J (dt N*a) ^ m ≤ 2 := by
  have he := (Wire.dt_zero.mul_const ((2*a*Fintype.card J)^2)).rexp
  rw [zero_mul,Real.exp_zero] at he
  filter_upwards [he.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 2)),eventually_gt_atTop (0:ℕ)]
    with N hN hn m hm
  have hu : 0 ≤ dt N*a := by unfold dt; positivity
  refine le_trans (pow_le_pow_left₀ (by unfold multiplier; positivity) (multiplier_bound J hu) m) ?_
  rw [← Real.exp_nat_mul]
  apply le_trans _ hN
  rw [Real.exp_le_exp]
  apply le_trans (mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ N by exact_mod_cast hm) (sq_nonneg _))
  apply le_of_eq
  unfold dt
  field_simp

end AH.Renewal
