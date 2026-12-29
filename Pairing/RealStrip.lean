module

public import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A real maximum principle on a closed imaginary time strip -/

@[expose] public section
noncomputable section
open Classical Filter Set
namespace AH.GibbsTrace

theorem real_strip {f : ℂ → ℂ} {b r K : ℝ} (hb : 0 < b) (hf : Differentiable ℂ f)
    (hk : ∀ z : ℂ, z.re ∈ Icc (0:ℝ) b → (f z).re ≤ K)
    (he : ∀ z : ℂ, z.re = 0 ∨ z.re = b → (f z).re ≤ r)
    (z : ℂ) (hz : z.re ∈ Icc (0:ℝ) b) : (f z).re ≤ r := by
  have hed (x : ℂ) (hx : x.re = 0 ∨ x.re = b) :
      ‖Complex.exp (f x)‖ ≤ Real.exp r := by rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (he x hx)
  rw [← Real.exp_le_exp,← Complex.norm_exp]
  refine PhragmenLindelof.vertical_strip (f := fun z => Complex.exp (f z))
    hf.cexp.diffContOnCl ?_ (fun x h => hed _ (.inl h)) (fun x h => hed _ (.inr h)) hz.1 hz.2
  refine ⟨0,div_pos Real.pi_pos (by linarith),0,Asymptotics.IsBigO.of_bound (Real.exp K) ?_⟩
  apply Filter.Eventually.filter_mono inf_le_right
  rw [eventually_principal]
  intro w hw
  change w.re ∈ Ioo (0:ℝ) b at hw
  simp only [Complex.norm_exp,zero_mul,Real.exp_zero,norm_one,mul_one,Real.exp_le_exp]
  exact hk w ⟨hw.1.le,hw.2.le⟩

theorem abs_real_strip {f : ℂ → ℂ} {b r K : ℝ} (hb : 0 < b) (hf : Differentiable ℂ f)
    (hk : ∀ z : ℂ, z.re ∈ Icc (0:ℝ) b → |(f z).re| ≤ K)
    (he : ∀ z : ℂ, z.re = 0 ∨ z.re = b → |(f z).re| ≤ r)
    (z : ℂ) (hz : z.re ∈ Icc (0:ℝ) b) : |(f z).re| ≤ r := by
  refine abs_le.mpr ⟨neg_le.mp ?_,real_strip hb hf (fun x h => (abs_le.mp (hk x h)).2)
    (fun x h => (abs_le.mp (he x h)).2) z hz⟩
  have h := real_strip (f := fun x => -f x) (K := K) (r := r) hb hf.neg
    (fun x h => by simpa using (neg_le.mp (abs_le.mp (hk x h)).1))
    (fun x h => by simpa using (neg_le.mp (abs_le.mp (he x h)).1)) z hz
  simpa using h

end AH.GibbsTrace
