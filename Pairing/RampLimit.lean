module

public import Pairing.RampWord
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A trace inequality for a gauge confined to a short time interval -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.Operator
namespace AH.TimeGauge

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ

variable [Nonempty ι]

theorem little_limit (v : ι → ℝ) (B : M) :
    Tendsto (fun k => (small k v B * (small k v B)ᵀ)^k) atTop
      (𝓝 (exp ((diagonal v+B)+(Bᵀ+diagonal v)))) := by
  let f (t : ℝ) := (exp (t • diagonal v) * exp (t • B)) *
    (exp (t • Bᵀ) * exp (t • diagonal v))
  have he (A : M) : HasDerivAt (fun t : ℝ => exp (t • A)) A 0 := by
    simpa using! (hasDerivAt_exp_smul_const A (0:ℝ))
  have hf : HasDerivAt f ((diagonal v+B)+(Bᵀ+diagonal v)) 0 := by
    simpa [f] using! ((he (diagonal v)).fun_mul (he B)).fun_mul
      ((he Bᵀ).fun_mul (he (diagonal v)))
  apply (product_limit hf (by simp [f])).congr'
  filter_upwards with k
  simp only [small,weight_eq,diagonal_smul,transpose_mul,← Matrix.exp_transpose,transpose_smul,
    diagonal_transpose,f]

omit [Nonempty ι] [Fintype ι] in
theorem exponent {n : ℕ} (hn : 0 < n) (v : ι → ℝ) (A : M) :
    n • ((diagonal v + dt (n+n) • A) + ((dt (n+n) • A)ᵀ + diagonal v)) =
      symmPart A + ((n:ℝ)+n) • diagonal v := by
  have he : (n:ℝ) * dt (n+n) = 1/2 := by
    rw [dt,Nat.cast_add]
    have hh : 0 < (n:ℝ) := by positivity
    field_simp; ring
  rw [← Nat.cast_smul_eq_nsmul ℝ,transpose_smul,smul_add,smul_add,smul_add,
    smul_smul,smul_smul,he,symmPart]
  module

theorem ramp_limit {n : ℕ} (hn : 0 < n) (v : ι → ℝ) (A : M) :
    Tendsto (fun m => moment (2^m*n) (small (2^m) v (dt (n+n) • A))) atTop
      (𝓝 (exp (symmPart A + ((n:ℝ)+n) • diagonal v)).trace) := by
  have ht : Tendsto (fun m : ℕ => (2:ℕ)^m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have he := (continuous_id.matrix_trace.tendsto _).comp
    (((little_limit v (dt (n+n) • A)).comp ht).pow n)
  rw [← Matrix.exp_nsmul,exponent hn] at he
  simpa only [moment,pow_mul,Function.comp_def,id_eq] using he

theorem ramp_trace {n : ℕ} (hn : 0 < n) {A : M} (ha : A.IsSymm) (v : ι → ℝ) :
    (weight v * exp A).trace ≤ max (exp A).trace
      (max (exp (A + ((n:ℝ)+n) • diagonal v)).trace
        (exp (symmPart (gauge v A) + ((n:ℝ)+n) • diagonal v)).trace) := by
  have hf := ramp_limit hn v A
  have e : symmPart A = A := by rw [symmPart,ha.eq]; module
  rw [e] at hf
  apply ge_of_tendsto (tendsto_const_nhds.max (hf.max (ramp_limit hn v (gauge v A))))
  exact Eventually.of_forall fun m => finite_trace ha v m n hn

end AH.TimeGauge
