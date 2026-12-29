module

public import Pairing.PathMoment
import Mathlib.Tactic.Positivity

/-! # A winding contribution to the heat trace -/

@[expose] public section
noncomputable section
open Classical Matrix Finset NormedSpace Filter Topology
open scoped Matrix.Norms.Operator
namespace AH.Second
open GibbsTrace Records

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem shift_exp (A : SqR ι) (c : ℝ) :
    exp (A + c • (1 : SqR ι)) = Real.exp c • exp A := by
  have h : Continuous (algebraMap ℝ (SqR ι)) := by
    simp_rw [show algebraMap ℝ (SqR ι) = (fun c : ℝ => c • (1 : SqR ι)) from
      funext fun _ => Algebra.algebraMap_eq_smul_one _]
    exact continuous_id.smul continuous_const
  have e := NormedSpace.map_exp (algebraMap ℝ (SqR ι)) h c
  rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,← Real.exp_eq_exp_ℝ] at e
  have ee : Real.exp c • (1 : SqR ι) = exp (c • (1 : SqR ι)) := e
  rw [Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right c),← ee,
    Matrix.mul_smul,mul_one]

theorem lower (A : SqR ι) (f : SqR ι →ₗ[ℝ] ℝ) (hf : ∀ n : ℕ, 0 ≤ f (A^n)) (L : ℕ) :
    (L.factorial : ℝ)⁻¹ * f (A^L) ≤ f (exp A) := by
  have h := f.toContinuousLinearMap.hasSum (expSeries_hasSum_exp (𝕂 := ℝ) A)
  simp only [expSeries_apply_eq,LinearMap.coe_toContinuousLinearMap',map_smul,smul_eq_mul] at h
  exact le_hasSum h L (fun n _ => mul_nonneg (by positivity) (hf n))

theorem trace_pos {A : SqR ι} {p : ι → ℝ} (ha : ∀ i j, 0 ≤ A i j)
    (hp : ∀ i, 0 ≤ p i) (j : ι) (hj : p j = 1) :
    1 ≤ (diagonal p * exp A).trace := by
  let f := (traceLinearMap ι ℝ ℝ).comp (LinearMap.mulLeft ℝ (diagonal p))
  have hh (n : ℕ) : ∀ i k, 0 ≤ (A^n) i k := by
    induction n with
    | zero => intro i k; simp only [pow_zero,Matrix.one_apply]; split <;> simp
    | succ n ih =>
      intro i k
      rw [pow_succ,Matrix.mul_apply]
      exact sum_nonneg fun l _ => mul_nonneg (ih ..) (ha ..)
  have hf (n : ℕ) : 0 ≤ f (A^n) := by
    change 0 ≤ (diagonal p * A^n).trace
    rw [trace]
    simp only [diag_apply,diagonal_mul]
    exact sum_nonneg fun i _ => mul_nonneg (hp i) (hh ..)
  refine le_trans ?_ (lower A f hf 0)
  simp only [Nat.factorial_zero,Nat.cast_one,inv_one,one_mul,pow_zero]
  change 1 ≤ (diagonal p * 1).trace
  rw [mul_one,trace_diagonal]
  exact hj.ge.trans (single_le_sum (f := p) (fun i _ => hp i) (mem_univ j))

theorem winding {A : SqR ι} (d : SqR ι) (ha : ∀ i j, 0 ≤ A i j)
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (a : ℕ → ι) (v w : ℝ)
    (h₁ : ∀ m, A (a (m+1)) (a m) = w)
    (h₂ : ∀ m, d (a (m+1)) (a m) = v)
    (L : ℕ) (hc : a L = a 0) (h₀ : p (a 0) = 1) :
    (L.factorial : ℝ)⁻¹ * (w^L * (L*v)^2) ≤
      acceleration (constant (diagonal p) * exp (pathJet A d)) := by
  let f := acceleration.comp (LinearMap.mulLeft ℝ (constant (diagonal p)))
  exact (mul_le_mul_of_nonneg_left (loop d ha p hp a v w h₁ h₂ L hc h₀)
    (by positivity)).trans (lower _ f (positive_trace d ha p hp) L)

end AH.Second
