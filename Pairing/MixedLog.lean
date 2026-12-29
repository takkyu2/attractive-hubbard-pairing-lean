module

public import Pairing.LogSeries
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Simultaneous edits: one propagator in each direction -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick
open GibbsTrace

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem inv_difference (U V : SqR ι) (hu : IsUnit U.det) (hv : IsUnit V.det) :
    V⁻¹ - U⁻¹ = -(V⁻¹ * (V-U) * U⁻¹) := by
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.nonsing_inv_mul _ hv,one_mul,mul_assoc,
    Matrix.mul_nonsing_inv _ hu,mul_one,neg_sub]

theorem mixed_slope (D A Y : SqR ι)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, IsUnit (D + t • A).det ∧ IsUnit (D + Y + t • A).det) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1,
      Real.log (D+Y+A).det - Real.log (D+A).det - (Real.log (D+Y).det - Real.log D.det) =
      -((D + Y + t • A)⁻¹ * Y * (D + t • A)⁻¹ * A).trace := by
  let f (s : ℝ) := Real.log (D+Y+s • A).det - Real.log (D+s • A).det
  let g (s : ℝ) := -((D+Y+s • A)⁻¹ * Y * (D+s • A)⁻¹ * A).trace
  have hf (s) (hs : s ∈ Set.Icc (0:ℝ) 1) : HasDerivAt f (g s) s := by
    obtain ⟨hu,hv⟩ := h s hs
    have he := (segment_deriv _ _ _ (isUnit_iff_ne_zero.mp hv)).sub
      (segment_deriv _ _ _ (isUnit_iff_ne_zero.mp hu))
    rw [← trace_sub,← Matrix.sub_mul,inv_difference _ _ hu hv,
      show D+Y+s • A - (D+s • A) = Y by abel,neg_mul,trace_neg] at he
    exact he
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one
    (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
    (fun s hs => hf s (Set.Ioo_subset_Icc_self hs))
  exact ⟨t,ht,by simpa [f,g] using he.symm⟩

theorem Resolves.mixed {A B Y Z W : SqR ι} (h : Resolves (B+Z) W)
    (ha : Controls A B) (hy : Controls Y Z) :
    |Real.log (1+Y+A).det - Real.log (1+A).det - Real.log (1+Y).det| ≤
      (W*Z*W*B).trace := by
  have hc (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      Controls (t • A) (B + Z) ∧ Controls (Y + t • A) (B + Z) := by
    have hm := ha.scale (show |t| ≤ 1 by rw [abs_of_nonneg ht.1]; exact ht.2)
    exact ⟨hm.mono (fun i j => le_add_of_nonneg_right (hy.pos i j)),by rw [add_comm Y]; exact hm.add hy⟩
  obtain ⟨t,ht,he⟩ := mixed_slope 1 A Y (fun t ht =>
    ⟨h.unit (hc t ht).1,by rw [add_assoc]; exact h.unit (hc t ht).2⟩)
  rw [det_one,Real.log_one,sub_zero,add_assoc (1 : SqR ι) Y (t • A)] at he
  obtain ⟨hp,hq⟩ := hc t (Set.Ioo_subset_Icc_self ht)
  rw [he,abs_neg]
  exact ((((h.inverse hq).mul hy).mul (h.inverse hp)).mul ha).tr

end AH.Wick
