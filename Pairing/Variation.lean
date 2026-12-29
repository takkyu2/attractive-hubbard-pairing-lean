module

public import Pairing.Kubo
public import Pairing.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-!
# Comparison of real second variations

The comparison is proved for genuine, globally differentiable trace
functions. Applying it with a constant upper majorant gives the sign
of the paramagnetic contribution.
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology NormedSpace
open scoped Matrix.Norms.Operator

namespace AH

theorem second_minimum {f g : ℝ → ℝ} {b : ℝ} (h : ∀ x, HasDerivAt f (g x) x)
    (e : HasDerivAt g b 0) (hm : ∀ x, f 0 ≤ f x) : 0 ≤ b := by
  have hz : g 0 = 0 := by
    rw [← (h 0).deriv]
    exact IsLocalMin.deriv_eq_zero (Eventually.of_forall hm : IsLocalMin f 0)
  by_contra! hn
  have he := e.tendsto_slope_zero.eventually_lt_const hn
  rw [eventually_nhdsWithin_iff] at he
  obtain ⟨r,hr,hd⟩ := Metric.eventually_nhds_iff.mp he
  obtain ⟨c,hc,hs⟩ := exists_hasDerivAt_eq_slope f g hr
    (continuous_iff_continuousAt.mpr (fun x => (h x).continuousAt)).continuousOn
    (fun x _ => h x)
  have hp : 0 < c := hc.1
  have hk := hd (y := c) (by rw [Real.dist_eq, sub_zero, abs_of_pos hp]; exact hc.2)
    (show c ∈ ({0} : Set ℝ)ᶜ from hp.ne')
  rw [zero_add, hz, sub_zero, hs, sub_zero, smul_eq_mul] at hk
  exact hk.not_ge (mul_nonneg (inv_nonneg.mpr hp.le) (div_nonneg (sub_nonneg.mpr (hm _)) hr.le))

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def sectionZ (A J : Matrix ι ι ℝ) (u : ℝ) := (exp (A + u • J)).trace
def sectionI (A J : Matrix ι ι ℝ) (u : ℝ) := (exp (A + u • J) * J).trace

theorem section_first (A J : Matrix ι ι ℝ) (u : ℝ) :
    HasDerivAt (sectionZ A J) (sectionI A J u) u := by
  apply pressure_deriv (Q := fun x : ℝ => A + x • J) (B := J)
  simpa only [one_smul] using! ((hasDerivAt_id' u).smul_const J).const_add A

theorem section_second (A J : Matrix ι ι ℝ) :
    HasDerivAt (sectionI A J) (form A J) 0 := by
  have he : HasDerivAt (fun x : ℝ => A + x • J) J 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const J).const_add A
  have h := (duhamel_deriv he).mul_const J
  rw [zero_smul, add_zero] at h
  exact (traceLinearMap ι ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h

theorem form_le {A J K : Matrix ι ι ℝ} (h : ∀ u, sectionZ A J u ≤ sectionZ A K u) :
    form A J ≤ form A K := by
  apply sub_nonneg.mp
  apply second_minimum (fun x => (section_first A K x).sub (section_first A J x))
    ((section_second A K).sub (section_second A J))
  intro x
  simp only [Pi.sub_apply, sectionZ, zero_smul, add_zero, sub_self]
  exact sub_nonneg.mpr (h x)

theorem form_nonpos [Nonempty ι] {A J : Matrix ι ι ℝ} (ha : A.IsSymm) (hj : Jᵀ = -J) :
    form A J ≤ 0 := by
  suffices h : form A J ≤ form A 0 by simpa [form] using h
  apply form_le
  intro u
  have he : symmPart (A + u • J) = A := by
    rw [symmPart, transpose_add, transpose_smul, ha.eq, hj]
    module
  have k := insertion (unit_bound ι) zero_le_one (A + u • J)
  simpa only [sectionZ, he, smul_zero, add_zero, mul_one, one_mul] using k

end AH
