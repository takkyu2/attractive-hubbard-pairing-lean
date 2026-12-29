module

public import Pairing.Intertwining
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Exponential suppression of a purely fast sector -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology NormedSpace
open scoped Matrix.Norms.Operator
namespace AH.Slow
open GibbsTrace

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def generator (D B C : SqR ι) (u : ℝ) := u⁻¹ • B + C - (u^2)⁻¹ • D

variable (B C : SqR ι) {d : ι → ℝ} {δ u : ℝ}

omit [Nonempty ι] in
theorem small {δ : ℝ} (h : 0 < δ) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ‖u⁻¹ • B+C‖ ≤ (u^2)⁻¹ * δ := by
  have he : Tendsto (fun u : ℝ => ‖u • B + u^2 • C‖) (𝓝[>] 0) (𝓝 0) := by
    have h' : Continuous (fun u : ℝ => ‖u • B + u^2 • C‖) := by fun_prop
    simpa using! (h'.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  filter_upwards [self_mem_nhdsWithin,he.eventually (ge_mem_nhds h)] with u hu hv
  have hp : 0 < u := hu
  rw [← show (u^2)⁻¹ • (u • B + u^2 • C) = u⁻¹ • B+C by
    rw [smul_add,smul_smul,smul_smul,inv_mul_cancel₀ (by positivity : u^2 ≠ 0),
      show (u^2)⁻¹*u = u⁻¹ by field_simp,one_smul],norm_smul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left hv (by positivity)

theorem damped (hu : 0 < u) (hd : ∀ i, 2*δ ≤ d i)
    (hb : ‖u⁻¹ • B+C‖ ≤ (u^2)⁻¹ * δ) (s : ℝ) (hs : 0 ≤ s) :
    ‖exp (s • generator (diagonal d) B C u)‖ ≤ Real.exp (-(s*(u^2)⁻¹*δ)) := by
  have hh (i : ι) : s*(u^2)⁻¹*(2*δ) ≤ ((s*(u^2)⁻¹) • d) i :=
    mul_le_mul_of_nonneg_left (hd i) (by positivity)
  rw [generator,smul_sub,smul_smul,← diagonal_smul]
  refine (shift_exp hh _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_smul,Real.norm_of_nonneg hs]
  linarith only [mul_le_mul_of_nonneg_left hb hs]

def PositiveDiagonal (D : SqR ι) := ∃ d, D = diagonal d ∧ ∀ i, 0 < d i

theorem extinct {D : SqR ι} (hd : PositiveDiagonal D) :
    Tendsto (fun u => exp (generator D B C u)) (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ u : ℝ in 𝓝[>] 0, Uniform (generator D B C u) 1 := by
  obtain ⟨d,rfl,h⟩ := hd
  obtain ⟨i,_,hi⟩ := exists_min_image univ d univ_nonempty
  let δ := d i / 2
  have hδ : 0 < δ := half_pos (h i)
  have hm (j) : 2*δ ≤ d j := by unfold δ; linarith only [hi j (mem_univ j)]
  constructor
  · have he : Tendsto (fun u : ℝ => u^2/δ) (𝓝[>] 0) (𝓝 0) := by
      simpa using! ((continuousAt_id.pow 2).div_const δ).continuousWithinAt
        (s := Set.Ioi (0:ℝ)) (x := 0) |>.tendsto
    refine squeeze_zero_norm' ?_ he
    filter_upwards [self_mem_nhdsWithin,small B C hδ] with u hu hh
    have hp : 0 < u := hu
    have hw := damped B C hp hm hh 1 zero_le_one
    rw [one_smul,one_mul,Real.exp_neg] at hw
    refine hw.trans ?_
    rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have ht := Real.add_one_le_exp ((u^2)⁻¹*δ)
    have h' : (u^2)⁻¹*δ * (u^2/δ) = 1 := by field_simp
    linarith only [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ u^2/δ),
      h',show 0 ≤ u^2/δ by positivity]
  filter_upwards [self_mem_nhdsWithin,small B C hδ] with u hu hh s hs
  have hp : 0 < u := hu
  have hs' := hs.1
  exact (damped B C hp hm hh s hs').trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

end AH.Slow
