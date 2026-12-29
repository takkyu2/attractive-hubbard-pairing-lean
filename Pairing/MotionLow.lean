module

public import Pairing.MotionUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Counting low frequencies yields a lower bound on the heat trace -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {r s : Dir I → ℝ} {t q σ T : ℝ}

theorem low_mode (hs : 1 ≤ σ) (hT : T ≤ 4*σ^2)
    (z : ZMod L) (hz : (z.val:ℝ) ≤ L/(16*σ)) :
    Real.exp (-1) ≤ Real.exp (-T * ‖ZMod.stdAddChar z - 1‖^2) := by
  have hs' : 0 < σ := zero_lt_one.trans_le hs
  have hL : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
  have hm : ‖ZMod.stdAddChar z - 1‖ ≤ 1/(2*σ) := by
    rw [ZMod.stdAddChar_apply,ZMod.toCircle_eq_circleExp, Circle.coe_exp,mul_comm _ Complex.I]
    apply le_trans Real.norm_exp_I_mul_ofReal_sub_one_le
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left Real.pi_le_four (by norm_num : (0:ℝ) ≤ 2))
      (div_le_div_of_nonneg_right hz hL.le) (by positivity) (by positivity))
    field_simp
    norm_num
  apply Real.exp_le_exp.mpr
  rw [neg_mul,neg_le_neg_iff]
  exact (mul_le_mul hT (pow_le_pow_left₀ (norm_nonneg _) hm 2) (sq_nonneg _) (by positivity)).trans_eq
    (by field_simp; norm_num)

theorem low_cycle (hs : 1 ≤ σ) (hT : T ≤ 4*σ^2) :
    (L:ℝ)*(Real.exp (-1)/(16*σ)) ≤ ∑ z : ZMod L, Real.exp (-T * ‖ZMod.stdAddChar z-1‖^2) := by
  let m := ⌈(L:ℝ)/(16*σ)⌉₊
  have hs' : 0 < σ := zero_lt_one.trans_le hs
  have hu : m ≤ L :=
    Nat.ceil_le.mpr (div_le_self (by positivity) (by linarith only [hs]))
  let e : ℕ → ZMod L := fun i => (i:ZMod L)
  have he (i) (hi : i ∈ range m) : (e i).val = i :=
    ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le hu)
  have hinj : Set.InjOn e (range m) := fun i hi j hj hh =>
    (he i hi).symm.trans ((congrArg ZMod.val hh).trans (he j hj))
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ ((range m).image e))
    (fun _ _ _ => (Real.exp_pos _).le))
  rw [sum_image hinj]
  refine le_trans ?_ (sum_le_sum fun i hi => low_mode hs hT (e i) ?_)
  · rw [sum_const,card_range,nsmul_eq_mul]
    exact le_trans (le_of_eq (by ring : (L:ℝ)*(Real.exp (-1)/(16*σ)) =
      ((L:ℝ)/(16*σ))*Real.exp (-1))) (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Real.exp_pos _).le)
  rw [he i hi]
  exact (Nat.lt_ceil.mp (mem_range.mp hi)).le

theorem trace_lower (I : Type) [Fintype I] (hs : 1 ≤ σ) (hT : T ≤ 4*σ^2) :
    (L:ℝ)^Fintype.card I * (Real.exp (-1)/(16*σ))^Fintype.card I ≤
      ∑ k : Torus I L, Real.exp (-T * dispersion k) := by
  have hs' : 0 < σ := zero_lt_one.trans_le hs
  simp only [dispersion,Finset.mul_sum,Real.exp_sum]
  rw [← Fintype.prod_sum (κ := fun _ : I => ZMod L)
    (f := fun _ z => Real.exp (-T * ‖ZMod.stdAddChar z-1‖^2)),prod_const,card_univ,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (low_cycle hs hT) _

end AH.Census.Group.Heat.Motion
