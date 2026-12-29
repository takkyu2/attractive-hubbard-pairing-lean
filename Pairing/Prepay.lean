module

public import Pairing.Rectified
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The recordwise bound recovers the mismatch price from forbidden pins -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace AH.Records
open GibbsTrace Wire

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A P : SqR ι} (hp : P * P = P)
include hp

theorem keep_power (B : SqR ι) {m : ℕ} (hm : 0 < m) :
    (P*B*P)^m = (1-P+P*B*P)^m * P := by
  have he : (1-P+P*B*P) * P = P*B*P := by
    rw [Matrix.add_mul,Matrix.sub_mul,hp,one_mul,sub_self,zero_add,mul_assoc _ P P,hp]
  induction m,hm using Nat.le_induction with
  | base => rw [pow_one,pow_one,he]
  | succ m hm ih =>
    rw [pow_succ,pow_succ,ih,mul_assoc _ (1-P+P*B*P),he,mul_assoc,
      ← mul_assoc P (P*B),← mul_assoc P P,hp]

theorem subZ_le (ha : A.IsSymm) (hs : P.IsSymm) (β : ℝ) :
    subZ A P β ≤ (thermal A β).trace := by
  simpa only [zero_mul,mul_zero,Real.exp_zero,one_mul,mul_one,subZ] using
    (subZ_compare (L := 1) (Q := 1) (μ := 0) ha hs isSymm_one hp (one_mul _)
      (by simp) (by simp) (by simp [ad]) β)

theorem keep_limit [Nonempty ι] {f : ℝ → SqR ι} (h₀ : f 0 = 1) {c β : ℝ}
    (h : HasDerivAt f ((-β) • A - c • (1 : SqR ι)) 0) :
    Tendsto (fun n => ((P*f (dt n)*P)^n).trace) atTop
      (𝓝 (Real.exp (-c) * subZ A P β)) := by
  let g (u : ℝ) := Real.exp (u*c) • f u
  have hg : HasDerivAt g ((-β) • A) 0 := by
    simpa only [h₀,zero_mul,Real.exp_zero,one_smul,one_mul,sub_add_cancel] using!
      (((hasDerivAt_id' (0:ℝ)).mul_const c).exp.fun_smul h)
  have hk : HasDerivAt (fun u => 1-P+P*g u*P) ((-β) • (P*A*P)) 0 := by
    simpa only [Matrix.mul_smul,Matrix.smul_mul] using!
      (((hg.const_mul P).mul_const P).const_add (1-P))
  have hz : 1-P+P*g 0*P = 1 := by simp [g,h₀,hp]
  have he := (continuous_id.matrix_trace.tendsto _).comp ((product_limit hk hz).mul_const P)
  refine (he.const_mul (Real.exp (-c))).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  change Real.exp (-c) * (((1-P+P*g (dt n)*P)^n)*P).trace = _
  rw [← keep_power hp _ hn]
  dsimp only [g]
  rw [Matrix.mul_smul,Matrix.smul_mul,smul_pow,trace_smul,smul_eq_mul,
    ← mul_assoc,← Real.exp_nat_mul,← Real.exp_add,← mul_assoc,dt,
    mul_inv_cancel₀ (by positivity : (n:ℝ) ≠ 0),one_mul,neg_add_cancel,Real.exp_zero,one_mul]
end

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I]
  (δ : I → X) (t U μ β : ℝ)

theorem prepaid_prices (hU : 0 < U) (hβ : 0 < β) :
    ∀ᶠ N : ℕ in atTop, ∀ M : Sites X, ∀ s : Bool, ∀ m : ℕ, N = m+m →
    Priced m (2*Z δ t U μ β) (verticalPrice (dt N * β * U/4) M)
      (protectedStep δ t U μ β M s (dt N)) := by
  rw [Filter.eventually_all]
  intro M
  rw [Filter.eventually_all]
  intro s
  have hz := Z_pos δ t U μ β
  have he := keep_limit (guard_sq M s) (show prepaid δ t U μ β M 0 = 1 from rectified_zero ..)
    (prepaid_deriv δ t U μ β M)
  have hb : Real.exp (-(β*U/2 * M.card)) * subZ (H δ t U μ) (guard M s) β <
      Real.exp (-(β*U/4)*M.card) * (2*Z δ t U μ β) := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (show subZ (H δ t U μ) (guard M s) β ≤ Z δ t U μ β from
        subZ_le (guard_sq M s) (H_symm ..) (guard_symm M s) β) (Real.exp_pos _).le)
    apply mul_lt_mul_of_le_of_lt_of_nonneg_of_pos _ (by linarith only [hz]) hz.le (Real.exp_pos _)
    rw [Real.exp_le_exp,← neg_mul]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith only [mul_pos hβ hU]
  filter_upwards [he.eventually (gt_mem_nhds hb),eventually_gt_atTop (0:ℕ)]
    with N hN hn m em
  apply priced_symm _ (p := verticalPrice (dt N * β * U/4) M)
    (compression_symm (prepaid_symm ..) (guard_symm M s)) (Real.exp_pos _)
  rw [← em,vertical_power M N hn]
  exact hN.le

end AH.Records
