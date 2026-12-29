module

public import Pairing.FastLimit
public import Pairing.Deflation
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! # An explicit residual and a comparison on the heat scale -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology NormedSpace
open scoped Matrix.Norms.Operator
namespace AH.Slow
open GibbsTrace
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def corrected (X Z : SqR ι) (u : ℝ) := 1+u • X+u^2 • Z

def residual (B C R S X Z : SqR ι) (u : ℝ) :=
  u • (B*Z+C*X-X*S-Z*R) + u^2 • (C*Z-Z*S)

variable (D B C R S X Z : SqR ι)

set_option maxHeartbeats 500000 in
theorem residual_eq (hr : R = B-D*X+X*D) (hs : S = C+B*X-X*R-D*Z+Z*D)
    {u : ℝ} (hu : u ≠ 0) :
    generator D B C u * corrected X Z u - corrected X Z u * generator D R S u =
      residual B C R S X Z u := by
  simp only [generator,corrected,residual,Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,
    Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one]
  rw [hs,hr]
  simp only [Matrix.mul_sub,Matrix.mul_add]
  ext i j
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.sub_apply]
  field_simp
  ring

theorem exponential_limit (hr : R = B-D*X+X*D) (hs : S = C+B*X-X*R-D*Z+Z*D)
    {K : ℝ} (hk : ∀ᶠ u in 𝓝[>] (0:ℝ), Uniform (generator D R S u) K)
    {T : SqR ι} (ht : Tendsto (fun u => exp (generator D R S u)) (𝓝[>] 0) (𝓝 T)) :
    Tendsto (fun u => exp (generator D B C u)) (𝓝[>] 0) (𝓝 T) := by
  let f (u : ℝ) := ‖1-corrected X Z u‖ + K * ‖residual B C R S X Z u‖
  have hc : Continuous f := by unfold f residual corrected; fun_prop
  have h₀ : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    simpa [f,residual,corrected] using!
      (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  have hd : Tendsto (fun u => exp (generator D B C u) - exp (generator D R S u))
      (𝓝[>] 0) (𝓝 0) := by
    have hh := h₀.const_mul (4*K)
    rw [mul_zero] at hh
    refine squeeze_zero_norm' ?_ hh
    filter_upwards [self_mem_nhdsWithin,hk,h₀.eventually (ge_mem_nhds (by norm_num :
      (0:ℝ) < 1/2))] with u hu hK hf
    have he : defect (generator D B C u) (generator D R S u) (corrected X Z u) K = f u := by
      rw [defect,residual_eq _ _ _ _ _ _ _ hr hs (ne_of_gt (show 0 < u from hu))]
    rw [← he] at hf ⊢
    exact transfer_bound hK _ hf
  simpa only [Pi.add_apply,sub_add_cancel,zero_add] using! hd.add ht

end AH.Slow
