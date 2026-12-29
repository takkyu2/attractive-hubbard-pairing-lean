module

public import Pairing.GateVariation
import Mathlib.Tactic.Abel

/-! # Finite-rank changes of a first-order system -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick
open GibbsTrace

variable {ι κ α : Type} [Fintype ι]

def gather (x : κ → ι) : Matrix κ ι ℝ :=
  Matrix.of fun i j => if x i = j then 1 else 0

theorem gather_mul (x : κ → ι) (M : Matrix ι α ℝ) (i : κ) (j : α) :
    (gather x * M) i j = M (x i) j := by simp [Matrix.mul_apply,gather]

theorem mul_scatter (x : κ → ι) (M : Matrix α ι ℝ) (i : α) (j : κ) :
    (M * (gather x)ᵀ) i j = M i (x j) := by simp [Matrix.mul_apply,gather]

theorem compression (x : κ → ι) (y : α → ι) (M : SqR ι) :
    gather x * M * (gather y)ᵀ = M.submatrix x y := by
  ext
  rw [mul_scatter,gather_mul]
  rfl

theorem projector [DecidableEq κ] {x : κ → ι} (h : Function.Injective x) :
    gather x * (gather x)ᵀ = 1 := by
  ext i j
  rw [mul_scatter,gather,Matrix.of_apply,Matrix.one_apply]
  simp only [h.eq_iff]

variable [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (D K : SqR ι) (U : Matrix ι κ ℝ) (V : Matrix κ ι ℝ)

theorem scattering_det (h : D * K = 1) :
    (D + U * V).det = D.det * (1 + V * K * U).det := by
  have hi : IsUnit D.det := isUnit_det_of_right_inverse h
  rw [Matrix.det_add_mul _ _ hi,Matrix.inv_eq_right_inv h]

theorem scattering (h : D * K = 1) :
    (D + U * V) * (K * U) = U * (1 + V * K * U) := by
  rw [Matrix.add_mul,← Matrix.mul_assoc,h,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one]
  simp only [Matrix.mul_assoc]

theorem transmission (h : D * K = 1) (hu : (1 + V * K * U).det ≠ 0) :
    (D + U * V)⁻¹ * U = K * U * (1 + V * K * U)⁻¹ := by
  have hi : IsUnit (D + U * V).det := by
    rw [scattering_det D K U V h]
    exact (isUnit_det_of_right_inverse h).mul (isUnit_iff_ne_zero.mpr hu)
  have he := congrArg (fun M : Matrix ι κ ℝ => (D + U * V)⁻¹ * M * (1 + V * K * U)⁻¹) (scattering D K U V h)
  rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hi,Matrix.one_mul,Matrix.mul_assoc ((D + U * V)⁻¹),
    Matrix.mul_assoc U,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hu),Matrix.mul_one] at he
  exact he.symm

end AH.Wick
