module

public import Pairing.Jet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Operator norm decay from a large diagonal, without normality -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology NormedSpace
open scoped Matrix.Norms.Operator
namespace AH.Slow
open GibbsTrace Records

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem shift_exp {d : ι → ℝ} {c : ℝ} (hc : ∀ i, c ≤ d i) (R : SqR ι) :
    ‖exp (R - diagonal d)‖ ≤ Real.exp (‖R‖-c) := by
  refine le_of_tendsto (euler_exp (R - diagonal d)).norm ?_
  have hd : ∀ᶠ n in atTop, ∀ i, dt n * d i ≤ 1 := by
    rw [eventually_all]
    intro i
    have h : Tendsto (fun n => dt n * d i) atTop (𝓝 0) := by
      simpa using (tendsto_nhds_of_tendsto_nhdsWithin dt_pos).mul_const (d i)
    exact h.eventually (ge_mem_nhds zero_lt_one)
  filter_upwards [hd,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (-(‖R‖-c)))] with n hn hm
  have hp : 0 ≤ dt n := by unfold dt; positivity
  have he : ‖(1 : SqR ι) - dt n • diagonal d‖ ≤ 1 - dt n*c := by
    rw [← diagonal_smul,← Matrix.diagonal_one,diagonal_sub,Matrix.linfty_opNorm_diagonal]
    obtain ⟨i⟩ := ‹Nonempty ι›
    rw [pi_norm_le_iff_of_nonneg
      (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (hc i) hp).trans (hn i)))]
    intro j
    rw [Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hn j))]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (hc j) hp) _
  have ht : ‖1 + dt n • (R - diagonal d)‖ ≤ 1 + (‖R‖-c)/(n:ℝ) := by
    rw [smul_sub,← add_sub_assoc,add_comm (1 : SqR ι),add_sub_assoc]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg hp]
    unfold dt at he ⊢
    rw [div_eq_inv_mul]
    linarith only [he]
  exact (norm_pow_le _ n).trans
    ((pow_le_pow_left₀ (norm_nonneg _) ht n).trans (Real.one_add_div_pow_le_exp (neg_le.mp hm)))

omit [Nonempty ι] in
theorem through {A B C : SqR ι} (h : A * B = B * C) :
    exp A * B = B * exp C := by
  have he := duhamel_eval A B C
  rw [h,sub_self] at he
  apply sub_eq_zero.mp
  rw [← he]
  simp [duhamel,bridge]

omit [Nonempty ι] in
theorem intertwining {A B C : SqR ι} (h : A * B = B * C) (t : ℝ) :
    exp (t • A) * B = B * exp (t • C) :=
  through (by rw [Matrix.smul_mul,Matrix.mul_smul,h])

end AH.Slow
