module

public import Pairing.Bounds
public import Pairing.Equilibrium
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Variational estimates between finite Gibbs traces
The spectral and tangent inequalities are adapted from Kou Misaki,
takkyu2/cubic-bose-hubbard-bec-lean (BH/{Equilibrium,TwoTime}.lean) (Apache-2.0).
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology NormedSpace
namespace AH.GibbsTrace

def weight (e s : ℝ) : ℝ := Real.exp (-s * e)

theorem weight_pos (e s : ℝ) : 0 < weight e s := Real.exp_pos _

theorem weight_add (e s t : ℝ) : weight e (s+t) = weight e s * weight e t := by
  unfold weight
  rw [← Real.exp_add, show -(s+t)*e = -s*e + -t*e by ring]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem sandwich_entry (U A : Matrix ι ι ℝ) (i k : ι) :
    (Uᵀ * A * U) i k = U.col i ⬝ᵥ A *ᵥ U.col k := by
  rw [Matrix.mul_assoc]
  rfl

theorem trace_spectral (U A : Matrix ι ι ℝ) (p : ι → ℝ) :
    (U * diagonal p * Uᵀ * A).trace = ∑ i, p i * (U.col i ⬝ᵥ A *ᵥ U.col i) := by
  rw [Matrix.mul_assoc, trace_mul_cycle]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal,
    sandwich_entry, mul_comm]

theorem reframe (U : Matrix ι ι ℝ) (hU : U * Uᵀ = 1) (A : Matrix ι ι ℝ) :
    U * (Uᵀ * A * U) * Uᵀ = A := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, one_mul, Matrix.mul_assoc, hU, mul_one]

theorem exp_spectral (U : Matrix ι ι ℝ) (hU : Uᵀ * U = 1) (E : ι → ℝ) (r : ℝ) :
    NormedSpace.exp (r • (U * diagonal E * Uᵀ)) =
      U * diagonal (fun i => Real.exp (r * E i)) * Uᵀ := by
  have hu : U⁻¹ = Uᵀ := Matrix.inv_eq_left_inv hU
  have hi : IsUnit U := ⟨⟨U, Uᵀ, mul_eq_one_comm.mp hU, hU⟩, rfl⟩
  rw [← hu, ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul,
    Matrix.exp_conj _ _ hi, Matrix.exp_diagonal]
  congr 3
  funext i
  rw [Pi.coe_exp, Pi.smul_apply, smul_eq_mul, Real.exp_eq_exp_ℝ]

theorem exp_trace (U : Matrix ι ι ℝ) (hU : Uᵀ * U = 1) (E : ι → ℝ) (r : ℝ) :
    (NormedSpace.exp (r • (U * diagonal E * Uᵀ))).trace =
      ∑ i, Real.exp (r * E i) := by
  rw [exp_spectral U hU, trace_mul_cycle, hU, one_mul, trace_diagonal]

abbrev SqR (ι : Type) := Matrix ι ι ℝ

/-- Imaginary time with a general self-adjoint potential. -/
def thermal (A : SqR ι) (β : ℝ) := exp ((-β) • A)

def total (A : SqR ι) (β : ℝ) : ℝ := (thermal A β).trace

def Gibbs (A : SqR ι) (β : ℝ) := (total A β)⁻¹ • thermal A β

def pot (A : SqR ι) (β : ℝ) := - Real.log (total A β) / β

theorem split_real {A : SqR ι} (hA : Aᵀ = A) :
    ∃ (U : SqR ι) (E : ι → ℝ), Uᵀ * U = 1 ∧ A = U * diagonal E * Uᵀ := by
  have h : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  refine ⟨h.eigenvectorUnitary,h.eigenvalues,?_,?_⟩
  · rw [← conjTranspose_eq_transpose_of_trivial]
    exact h.eigenvectorUnitary.property.1
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact h.spectral_theorem

theorem thermal_form {A U : SqR ι} {E : ι → ℝ} (hu : Uᵀ * U = 1)
    (ha : A = U * diagonal E * Uᵀ) (β : ℝ) :
    thermal A β = U * diagonal (fun i => weight (E i) β) * Uᵀ := by
  rw [thermal, ha, exp_spectral U hu]
  rfl

theorem total_form {A U : SqR ι} {E : ι → ℝ} (hu : Uᵀ * U = 1)
    (ha : A = U * diagonal E * Uᵀ) (β : ℝ) :
    total A β = ∑ i, weight (E i) β := by
  rw [total, thermal_form hu ha, trace_mul_cycle,hu,one_mul,trace_diagonal]

theorem total_pos [Nonempty ι] {A : SqR ι} (hA : Aᵀ = A) (β : ℝ) : 0 < total A β := by
  obtain ⟨U,E,hu,ha⟩ := split_real hA
  rw [total_form hu ha]
  exact sum_pos (fun _ _ => weight_pos _ _) univ_nonempty

theorem Gibbs_trace [Nonempty ι] {A : SqR ι} (hA : Aᵀ = A) (β : ℝ) :
    (Gibbs A β).trace = 1 := by
  rw [Gibbs,trace_smul,smul_eq_mul]
  exact inv_mul_cancel₀ (total_pos hA β).ne'

theorem thermal_symm {A : SqR ι} (hA : Aᵀ = A) (β : ℝ) :
    (thermal A β)ᵀ = thermal A β := by
  obtain ⟨U,E,hu,ha⟩ := split_real hA
  rw [thermal_form hu ha, transpose_mul, transpose_mul, transpose_transpose,
    diagonal_transpose, Matrix.mul_assoc]

theorem Gibbs_symm {A : SqR ι} (hA : Aᵀ = A) (β : ℝ) :
    (Gibbs A β)ᵀ = Gibbs A β := by
  rw [Gibbs, transpose_smul, thermal_symm hA]

theorem thermal_add {A : SqR ι} (hA : Aᵀ = A) (β s : ℝ) :
    thermal A (β+s) = thermal A β * thermal A s := by
  obtain ⟨U,E,hu,ha⟩ := split_real hA
  simp_rw [thermal_form hu ha, weight_add, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hu,
    one_mul, ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]

variable {κ : Type} [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] in
theorem rotate_norm (C D : Matrix κ ι ℝ) {R : SqR κ} (hr : Rᵀ * R = 1)
    (U : SqR ι) (i : ι) :
    U.col i ⬝ᵥ (Cᵀ * D) *ᵥ U.col i = ∑ k, (Rᵀ * C * U) k i * (Rᵀ * D * U) k i := by
  change _ = ((Rᵀ * C) *ᵥ U.col i) ⬝ᵥ ((Rᵀ * D) *ᵥ U.col i)
  conv_rhs =>
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      transpose_transpose, mulVec_mulVec, mul_eq_one_comm.mp hr, one_mulVec]
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]

theorem thermal_contract {A U : SqR ι} {E : ι → ℝ} (hu : Uᵀ * U = 1)
    (ha : A = U * diagonal E * Uᵀ) (β : ℝ) {R : SqR κ} (hr : Rᵀ * R = 1)
    (C D : Matrix κ ι ℝ) :
    (thermal A β * (Cᵀ * D)).trace =
    ∑ i, ∑ k, weight (E i) β * ((Rᵀ * C * U) k i * (Rᵀ * D * U) k i) := by
  rw [thermal_form hu ha, trace_spectral]
  simp only [rotate_norm C D hr, mul_sum]

theorem energy_cross {A U : SqR ι} {E : ι → ℝ} (hu : Uᵀ * U = 1)
    (ha : A = U * diagonal E * Uᵀ) {D R : SqR κ} {F : κ → ℝ}
    (hr : Rᵀ * R = 1) (hd : D = R * diagonal F * Rᵀ)
    (C : Matrix κ ι ℝ) (k : κ) (i : ι) :
    (Rᵀ * (D * C - C * A) * U) k i = (F k - E i) * (Rᵀ * C * U) k i := by
  have hd' : Rᵀ * D = diagonal F * Rᵀ := by
    rw [hd,← Matrix.mul_assoc, ← Matrix.mul_assoc, hr, one_mul]
  have ha' : A * U = U * diagonal E := by
    rw [ha,Matrix.mul_assoc, hu, mul_one]
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc Rᵀ D, hd', Matrix.mul_assoc (diagonal F),
    Matrix.mul_assoc (diagonal F), Matrix.mul_assoc Rᵀ (C * A), Matrix.mul_assoc C, ha',
    ← Matrix.mul_assoc C, ← Matrix.mul_assoc Rᵀ (C * U), Matrix.mul_assoc Rᵀ C U,
    Matrix.sub_apply, diagonal_mul, mul_diagonal]
  ring

theorem scalar_transition (e d c β μ : ℝ) :
    (1+β*μ)*(weight e β * (c*c)) ≤
      β * (weight e β * (c * ((d-e)*c))) + Real.exp (β*μ) * (weight d β * (c*c)) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (β*(μ+e-d))) (weight_pos e β).le
  have he : weight e β * Real.exp (β*(μ+e-d)) = Real.exp (β*μ) * weight d β := by
    unfold weight
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [he] at h
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg c)]

theorem thermal_change {A : SqR ι} {D : SqR κ} (hA : Aᵀ = A) (hD : Dᵀ = D)
    (C : Matrix κ ι ℝ) (β μ : ℝ) :
    (1+β*μ) * (thermal A β * (Cᵀ * C)).trace ≤
      β * (thermal A β * (Cᵀ * (D * C - C * A))).trace +
      Real.exp (β*μ) * (thermal D β * (C * Cᵀ)).trace := by
  obtain ⟨U,E,hu,ha⟩ := split_real hA
  obtain ⟨R,F,hr,hd⟩ := split_real hD
  have he := thermal_contract hr hd β hu Cᵀ Cᵀ
  have ht : Uᵀ * Cᵀ * R = (Rᵀ * C * U)ᵀ := by
    rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [transpose_transpose,ht,sum_comm] at he
  rw [thermal_contract hu ha β hr, thermal_contract hu ha β hr, he]
  simp only [mul_sum, ← sum_add_distrib, energy_cross hu ha hr hd, Matrix.transpose_apply]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => scalar_transition _ _ _ _ _

theorem total_gap [Nonempty ι] {A : SqR ι} (hA : Aᵀ = A) {β : ℝ} (hβ : 0 < β) :
    Real.exp (β * pot A β) * total A β = 1 := by
  rw [pot, mul_div_cancel₀ _ hβ.ne', Real.exp_neg, Real.exp_log (total_pos hA _),
    inv_mul_cancel₀ (total_pos hA _).ne']

theorem Gibbs_change [Nonempty ι] [Nonempty κ] {A : SqR ι} {D : SqR κ}
    (hA : Aᵀ = A) (hD : Dᵀ = D) (C : Matrix κ ι ℝ) {β : ℝ} (hβ : 0 < β) (μ : ℝ) :
    (1+β*μ) * (Gibbs A β * (Cᵀ * C)).trace ≤
      β * (Gibbs A β * (Cᵀ * (D * C - C * A))).trace +
      Real.exp (β * (μ + pot A β - pot D β)) * (Gibbs D β * (C * Cᵀ)).trace := by
  have h := mul_le_mul_of_nonneg_left (thermal_change hA hD C β μ) (inv_nonneg.mpr (total_pos hA β).le)
  simp only [Gibbs, Matrix.smul_mul, trace_smul, smul_eq_mul]
  have he : Real.exp (β * (μ + pot A β - pot D β)) * (total D β)⁻¹ =
      Real.exp (β*μ) * (total A β)⁻¹ := by
    rw [mul_sub,mul_add,Real.exp_sub,Real.exp_add,
      eq_inv_of_mul_eq_one_left (total_gap hA hβ),eq_inv_of_mul_eq_one_left (total_gap hD hβ),
      div_mul_cancel₀ _ (inv_ne_zero (total_pos hD β).ne')]
  rw [← mul_assoc (Real.exp _), he]
  linarith only [h]

theorem pot_comparison [Nonempty ι] {A D : SqR ι} (hA : Aᵀ = A) (hD : Dᵀ = D)
    {β : ℝ} (hβ : 0 < β) :
    pot D β - pot A β ≤ (Gibbs A β * (D-A)).trace := by
  have h := Gibbs_change hA hD 1 hβ (pot D β - pot A β)
  simp only [transpose_one, one_mul, mul_one, Gibbs_trace hA, Gibbs_trace hD,
    sub_add_cancel, sub_self,mul_zero,Real.exp_zero] at h
  exact le_of_mul_le_mul_left (by linarith only [h]) hβ

def ad (A D : SqR ι) := A * D - D * A

omit [DecidableEq ι] in
theorem ad_transpose (C : SqR ι) {A : SqR ι} (ha : Aᵀ = A) :
    (ad A C)ᵀ = -ad A Cᵀ := by
  rw [ad,transpose_sub,transpose_mul,transpose_mul,ha,ad,neg_sub]

theorem double_ad [Nonempty ι] {A : SqR ι} (ha : Aᵀ = A) (C : SqR ι) {β : ℝ}
    (hβ : 0 < β) : 0 ≤ (Gibbs A β * ad Cᵀ (ad A C)).trace := by
  have h := add_le_add (Gibbs_change ha ha C hβ 0) (Gibbs_change ha ha Cᵀ hβ 0)
  simp only [transpose_transpose, mul_zero, add_zero, one_mul, zero_add, sub_self,
    Real.exp_zero] at h
  have ht : (Gibbs A β * (ad A C * Cᵀ)).trace =
      -(Gibbs A β * (C * ad A Cᵀ)).trace := by
    rw [← trace_transpose,transpose_mul, transpose_mul, ad_transpose C ha, transpose_transpose,
      Gibbs_symm ha, trace_mul_comm, mul_neg, mul_neg, trace_neg]
  rw [ad, mul_sub, trace_sub, ht]
  unfold ad
  exact le_of_mul_le_mul_left (by linarith only [h]) hβ

end AH.GibbsTrace
