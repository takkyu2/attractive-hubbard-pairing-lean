module

public import Pairing.CycleBound
public import Pairing.Compressed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Euler steps in a fixed subspace and their normalized trace limit -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology NormedSpace
open scoped Matrix.Norms.Operator
namespace AH.Wire
open GibbsTrace

section General
variable {ι : Type} [Fintype ι] [DecidableEq ι] (A P : SqR ι)

def stepM (h : ℝ) : SqR ι := 1 + h • (-A)

omit [Fintype ι] in
theorem step_symm (hA : A.IsSymm) (h : ℝ) : (stepM A h).IsSymm :=
  isSymm_one.add (hA.neg.smul h)

theorem project_step (hp : P*P = P) (h : ℝ) :
    P * stepM A h * P = stepM (P*A*P) h * P := by
  rw [stepM,stepM,Matrix.mul_add,mul_one,Matrix.add_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.add_mul,one_mul,Matrix.smul_mul,mul_neg,neg_mul,neg_mul,
    mul_assoc (P*A),hp]

theorem project_pow (hp : P*P = P) (h : ℝ) {N : ℕ} (hn : 0 < N) :
    (P * stepM A h * P)^N = (stepM (P*A*P) h)^N * P := by
  induction N,hn using Nat.le_induction with
  | base => rw [pow_one,pow_one,project_step A P hp]
  | succ N hn ih =>
    rw [pow_succ,pow_succ,ih,mul_assoc _ P (P*stepM A h*P),← mul_assoc P (P*stepM A h),
      ← mul_assoc P P,hp,project_step A P hp,mul_assoc (_^N) _ P]

theorem step_tends [Nonempty ι] (β : ℝ) :
    Tendsto (fun N => (stepM A (dt N * β))^N) atTop (𝓝 (thermal A β)) := by
  have he : HasDerivAt (fun x : ℝ => 1 + x • ((-β) • A)) ((-β) • A) 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const ((-β) • A)).const_add 1
  simpa only [stepM,thermal,smul_smul,mul_neg,neg_smul,smul_neg] using!
    product_limit he (by simp)

theorem projected_limit [Nonempty ι] (hp : P*P = P) (β : ℝ) :
    Tendsto (fun N => ((P * stepM A (dt N * β) * P)^N).trace) atTop (𝓝 (subZ A P β)) := by
  apply ((continuous_id.matrix_trace.tendsto _).comp ((step_tends (P*A*P) β).mul_const P)).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  exact congrArg Matrix.trace (project_pow A P hp (dt N * β) hN).symm

theorem priced_symm (hA : A.IsSymm) {p Z : ℝ} (hp : 0 < p) {m : ℕ}
    (h : (A^(m+m)).trace ≤ p^(m+m) * Z) : Priced m Z p A := by
  refine ⟨p⁻¹ • A,(smul_inv_smul₀ hp.ne' A).symm,?_⟩
  rw [transpose_smul,hA.eq,← pow_two,← pow_mul,two_mul,smul_pow,trace_smul,smul_eq_mul,inv_pow]
  exact (inv_mul_le_iff₀ (by positivity)).mpr h
end General

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I] {δ : I → X}
  (hs : Simple δ) (t : ℝ) {U μ β : ℝ} (hU : 0 < U) (hμ : μ ≤ -U/2) (hβ : 0 < β)

def verticalPrice (a : ℝ) (M : Sites X) := Real.exp (-a * M.card)

omit [Fintype X] [AddCommGroup X] in
theorem vertical_power (M : Sites X) (N : ℕ) (hn : 0 < N) :
    verticalPrice (dt N * β * U / 4) M ^ N = Real.exp (-(β*U/4) * M.card) := by
  rw [verticalPrice,← Real.exp_nat_mul,dt]
  congr 1
  have hn' : (N:ℝ) ≠ 0 := by positivity
  field_simp

include hs hU hμ hβ
theorem eventually_project :
    ∀ᶠ N : ℕ in atTop, ∀ M : Sites X, ∀ m : ℕ, N = m+m →
    Priced m (2*Z δ t U μ β) (verticalPrice (dt N * β * U/4) M)
      (mask M * stepM (H δ t U μ) (dt N * β) * mask M) := by
  rw [Filter.eventually_all]
  intro M
  have hz : 0 < Z δ t U μ β := total_pos (H_symm δ t U μ).eq _
  have hb : subZ (H δ t U μ) (mask M) β < Real.exp (-(β*U/4) * M.card) * (2*Z δ t U μ β) := by
    apply lt_of_le_of_lt (subZ_bound hs t U μ β M)
    apply mul_lt_mul_of_le_of_lt_of_nonneg_of_pos _ (by linarith only [hz]) hz.le (Real.exp_pos _)
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)
  filter_upwards [(projected_limit (H δ t U μ) (mask M) (mask_sq _) β).eventually (gt_mem_nhds hb),
    eventually_gt_atTop (0:ℕ)] with N hN hn m he
  apply priced_symm _ (p := verticalPrice (dt N * β * U/4) M) (compression_symm (step_symm _ (H_symm ..) _) (mask_symm _)) (Real.exp_pos _)
  rw [← he,vertical_power M N hn]
  exact hN.le

end AH.Wire
