module

public import Pairing.LocalKMS
public import Pairing.MixedHeat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Left multipliers on the thermal Hilbert space and contractions in an energy basis -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.GibbsTrace

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {T U A B : SqR ι} {β r s : ℝ}

def Acts (T : SqR ι) (β : ℝ) (B : SqR ι) (r : ℝ) :=
  ∀ C, rms T β (B * C) ≤ r * rms T β C

omit [Nonempty ι] in
theorem Acts.mul (h : Acts T β A r) (hr : 0 ≤ r) (k : Acts T β B s) :
    Acts T β (A*B) (r*s) := by
  intro C
  rw [mul_assoc,mul_assoc]
  exact (h _).trans (mul_le_mul_of_nonneg_left (k _) hr)

theorem Acts.rms_le (ht : T.IsSymm) (h : Acts T β B r) : rms T β B ≤ r := by
  simpa [rms,ev_one ht] using h 1

theorem from_bound (ht : T.IsSymm) (h : Bound B r) (hr : 0 ≤ r) : Acts T β B r :=
  rms_mul ht β h hr

def spectral (U : SqR ι) (f : ι → ℝ) := U * diagonal f * Uᵀ

omit [Nonempty ι] in
theorem spectral_sym (U : SqR ι) (f : ι → ℝ) : (spectral U f)ᵀ = spectral U f := by
  simp [spectral,transpose_mul,mul_assoc]

omit [Nonempty ι] in
theorem spectral_product (hu : Uᵀ * U = 1) (f g : ι → ℝ) :
    spectral U f * spectral U g = spectral U (fun i => f i * g i) := by
  rw [spectral,spectral,spectral,mul_assoc,mul_assoc,← mul_assoc Uᵀ,← mul_assoc Uᵀ,hu,one_mul,
    ← mul_assoc,← mul_assoc,mul_assoc U (diagonal f) (diagonal g),diagonal_mul_diagonal]

omit [Nonempty ι] in
theorem spectral_comm (hu : Uᵀ * U = 1) {E : ι → ℝ} (ht : T = U * diagonal E * Uᵀ) (f : ι → ℝ) :
    Commute T (spectral U f) := by
  rw [ht]
  change spectral U E * spectral U f = spectral U f * spectral U E
  rw [spectral_product hu,spectral_product hu]
  simp only [mul_comm]

theorem spectral_contraction (ht : T.IsSymm) (hu : Uᵀ * U = 1)
    {f : ι → ℝ} (hf : ∀ i, |f i| ≤ 1) : Acts T β (spectral U f) 1 := by
  let g := fun i => Real.sqrt (1 - f i * f i)
  have he (i) : f i * f i + g i * g i = 1 := by
    have h : f i * f i ≤ 1 := by nlinarith [sq_abs (f i),hf i,abs_nonneg (f i)]
    rw [← sq]
    unfold g
    nlinarith [Real.sq_sqrt (sub_nonneg.mpr h)]
  have ho : U * Uᵀ = 1 := mul_eq_one_comm.mp hu
  have hid : (spectral U f)ᵀ * spectral U f + (spectral U g)ᵀ * spectral U g = 1 := by
    rw [spectral_sym,spectral_sym,spectral_product hu,spectral_product hu,
      spectral,spectral,← Matrix.add_mul,← Matrix.mul_add,diagonal_add]
    simp only [he,diagonal_one,mul_one,ho]
  intro C
  rw [one_mul]
  apply le_of_sq_le_sq _ (rms_nonneg ..)
  rw [rms_sq ht,rms_sq ht]
  have hn := ev_square ht β (spectral U g * C)
  apply le_trans (le_add_of_nonneg_right hn)
  rw [← ev_add,transpose_mul,transpose_mul]
  simp only [mul_assoc]
  have h₁ := congrArg (fun A => Cᵀ * A * C) hid
  simp only [Matrix.mul_add,Matrix.add_mul,mul_one,mul_assoc] at h₁
  rw [h₁]

end AH.GibbsTrace
