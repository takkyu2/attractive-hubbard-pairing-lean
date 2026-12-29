module

public import Pairing.RealStrip
public import Pairing.MixedHeat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An endpoint bound with real multipliers of modulus at most one -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.GibbsTrace

variable {ι : Type} [Fintype ι] (E : ι → ℝ) (β : ℝ) (c : ι → ι → ℝ)

def wave (z : ℂ) := ∑ i, ∑ j, Complex.exp (-((β:ℂ)-z)*E i + -z*E j) * c i j

def mode (s : ℝ) (f g : ι → ℝ) :=
  ∑ i, ∑ j, weight (E i) (β-s) * weight (E j) s * (f i * g j * c i j)

theorem wave_diff : Differentiable ℂ (wave E β c) := by
  apply Differentiable.fun_sum
  intro i _
  apply Differentiable.fun_sum
  intro j _
  exact ((((differentiable_const _).sub differentiable_id).neg.mul_const _).add
    (differentiable_id.neg.mul_const _)).cexp.mul_const _

def cosMode (t : ℝ) (i : ι) := Real.cos (t*E i)
def sinMode (t : ℝ) (i : ι) := Real.sin (t*E i)

theorem wave_re (z : ℂ) : (wave E β c z).re =
    mode E β c z.re (cosMode E z.im) (cosMode E z.im) +
    mode E β c z.re (sinMode E z.im) (sinMode E z.im) := by
  simp only [wave,mode,Complex.re_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have hi : (-((β:ℂ)-z)*E i + -z*E j).im = z.im*E i - z.im*E j := by
    simp; ring
  rw [Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.ofReal_re,Complex.exp_re,hi,
    Real.cos_sub]
  simp only [Complex.add_re,Complex.mul_re,Complex.neg_re,Complex.sub_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Real.exp_add,cosMode,sinMode,weight]
  ring

theorem wave_real (s : ℝ) : (wave E β c s).re =
    ∑ i, ∑ j, weight (E i) (β-s) * weight (E j) s * c i j := by
  simp [wave_re,mode,cosMode,sinMode]

theorem wave_cap (z : ℂ) (hz : z.re ∈ Set.Icc (0:ℝ) β) :
    |(wave E β c z).re| ≤ ∑ i, ∑ j, Real.exp (β*(|E i|+|E j|))*|c i j| := by
  apply le_trans (Complex.abs_re_le_norm _)
  apply le_trans (norm_sum_le ..)
  apply sum_le_sum
  intro i _
  apply le_trans (norm_sum_le ..)
  apply sum_le_sum
  intro j _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  simp only [Real.exp_le_exp,Complex.add_re,Complex.mul_re,Complex.neg_re,Complex.sub_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_add]
  have he (x t : ℝ) (ht : 0 ≤ t) (hu : t ≤ β) : -t*x ≤ β*|x| := by
    rw [neg_mul,← mul_neg]
    exact (mul_le_mul_of_nonneg_left (neg_le_abs x) ht).trans (mul_le_mul_of_nonneg_right hu
      (abs_nonneg x))
  exact add_le_add (he _ _ (sub_nonneg.mpr hz.2) (sub_le_self _ hz.1)) (he _ _ hz.1 hz.2)

theorem strip_wave {r s : ℝ} (hb : 0 < β) (hs : s ∈ Set.Icc (0:ℝ) β)
    (he : ∀ (u : ℝ), u = 0 ∨ u = β → ∀ f g, (∀ i, |f i| ≤ 1) → (∀ j, |g j| ≤ 1) →
      |mode E β c u f g| ≤ r) :
    |∑ i, ∑ j, weight (E i) (β-s)*weight (E j) s*c i j| ≤ 2*r := by
  rw [← wave_real]
  refine abs_real_strip hb (wave_diff E β c) (wave_cap E β c) ?_ (s:ℂ) hs
  intro z hz
  rw [wave_re,two_mul]
  exact (abs_add_le ..).trans (add_le_add
    (he _ hz _ _ (fun _ => Real.abs_cos_le_one _) (fun _ => Real.abs_cos_le_one _))
    (he _ hz _ _ (fun _ => Real.abs_sin_le_one _) (fun _ => Real.abs_sin_le_one _)))

end AH.GibbsTrace
