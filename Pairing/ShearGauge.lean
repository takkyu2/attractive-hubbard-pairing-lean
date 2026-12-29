module

public import Pairing.CurrentMean
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Moving the cut separately at each point of an interpolated trace -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Wick.Flux
open GibbsTrace

variable {ι κ σ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

def shift (A D : Matrix ι κ ℝ) (q : ι → ℝ) (p : κ → ℝ) :=
  D - diagonal q * A + A * diagonal p

theorem shift_apply (A D : Matrix ι κ ℝ) (q : ι → ℝ) (p : κ → ℝ) (i j) :
    shift A D q p i j = D i j - (q i - p j) * A i j := by
  simp only [shift,Matrix.add_apply,Matrix.sub_apply,diagonal_mul,mul_diagonal]
  ring

theorem shift_mul (A D : Matrix ι κ ℝ) (B E : Matrix κ σ ℝ)
    (q : ι → ℝ) (p : κ → ℝ) (r : σ → ℝ) :
    shift (A*B) (D*B+A*E) q r = shift A D q p * B + A * shift B E p r := by
  simp only [shift,Matrix.mul_add,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
  abel

theorem shift_inv {A : SqR ι} (h : A.det ≠ 0) (D : SqR ι) (q p : ι → ℝ) :
    shift A⁻¹ (-(A⁻¹ * D * A⁻¹)) p q = -(A⁻¹ * shift A D q p * A⁻¹) := by
  rw [shift,shift,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,
    ← Matrix.mul_assoc A⁻¹ A,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),one_mul,
    ← Matrix.mul_assoc A⁻¹ (diagonal q) A,Matrix.mul_assoc (A⁻¹ * diagonal q),
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),mul_one]
  abel

theorem cancel {A : SqR ι} {t : ℝ} (ht : t ≠ 0) (h : (along A t).det ≠ 0)
    (D : SqR ι) (q : ι → ℝ) (i : ι) :
    ((along A t)⁻¹ * D * (along A t)⁻¹) i i =
      ((along A t)⁻¹ * shift A D q q * (along A t)⁻¹) i i := by
  let Z := (along A t)⁻¹
  have he : Z * (t • A) = 1 - Z := by
    have hh := nonsing_inv_mul (along A t) (isUnit_iff_ne_zero.mpr h)
    rw [along,Matrix.mul_add,mul_one,add_comm] at hh
    exact eq_sub_of_add_eq hh
  have hf : (t • A) * Z = 1 - Z := by
    have hh := mul_nonsing_inv (along A t) (isUnit_iff_ne_zero.mpr h)
    rw [along,Matrix.add_mul,one_mul,add_comm] at hh
    exact eq_sub_of_add_eq hh
  have hh : t • (Z*shift A D q q*Z) =
      t • (Z*D*Z) - Z*diagonal q + diagonal q*Z := by
    rw [shift,Matrix.mul_add,Matrix.mul_sub,Matrix.add_mul,Matrix.sub_mul,
      ← Matrix.mul_assoc Z (diagonal q),Matrix.mul_assoc (Z*diagonal q),
      ← Matrix.mul_assoc Z A,smul_add,smul_sub,← Matrix.mul_smul (Z*diagonal q),
      ← Matrix.smul_mul t A Z,hf,← Matrix.smul_mul t (Z*A*diagonal q),← Matrix.smul_mul t (Z*A),← Matrix.mul_smul Z,he,
      Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,mul_one,one_mul]
    abel
  have hu := congrArg (fun B : SqR ι => B i i) hh
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.sub_apply,
    diagonal_mul,mul_diagonal,mul_comm (q i),sub_add_cancel] at hu
  exact (mul_left_cancel₀ ht hu).symm

theorem shifted {A : SqR ι} (h : A.det ≠ 0) (D : SqR ι) (q p : ι → ℝ) :
    observe A D = (∑ i, q i) - (∑ i, p i) + observe A (shift A D q p) := by
  rw [observe,observe,shift,Matrix.mul_add,Matrix.mul_sub,← Matrix.mul_assoc A⁻¹ A,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),one_mul,trace_add,trace_sub,
    ← Matrix.mul_assoc A⁻¹ (diagonal q),trace_mul_cycle,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),one_mul,trace_diagonal,trace_diagonal]
  abel

theorem shift_add (A B D E : Matrix ι κ ℝ) (q : ι → ℝ) (p : κ → ℝ) :
    shift (A+B) (D+E) q p = shift A D q p + shift B E q p := by
  simp only [shift,Matrix.mul_add,Matrix.add_mul]; abel

theorem shift_sub (A B D E : Matrix ι κ ℝ) (q : ι → ℝ) (p : κ → ℝ) :
    shift (A-B) (D-E) q p = shift A D q p - shift B E q p := by
  simp only [shift,Matrix.mul_sub,Matrix.sub_mul]; abel

end AH.Wick.Flux
