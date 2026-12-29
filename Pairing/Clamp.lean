module

public import Pairing.Majorant
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Close an extra boundary row against the unmatched column -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace

variable {ι : Type} [Fintype ι] [DecidableEq ι] (M F : SqR ι) (i j : ι)

def clamp := M.updateRow i ((-1 : ℝ) • Pi.single j 1)

theorem clamp_det (h : M * F = 1) : (clamp M i j).det = -M.det * F j i := by
  have he : M.adjugate = M.det • F := by
    rw [← Matrix.one_mul F,← Matrix.smul_mul,← adjugate_mul,Matrix.mul_assoc,h,mul_one]
  rw [clamp,det_updateRow_smul,← Matrix.adjugate_apply,he,Matrix.smul_apply,smul_eq_mul]
  ring

def corrected (q : ℝ) : SqR ι :=
  Matrix.of fun u v => F u v + F u i * (F j v + (1 : SqR ι) i v) / q

theorem corrected_product (h : M*F = 1) (q : ℝ) (u v : ι) :
    (M * corrected F i j q) u v =
      (1 : SqR ι) u v + (1 : SqR ι) u i * (F j v + (1 : SqR ι) i v) / q := by
  rw [Matrix.mul_apply]
  simp only [corrected,Matrix.of_apply,mul_add,mul_div_assoc',← mul_assoc,sum_add_distrib,
    ← sum_div,← Finset.sum_mul]
  rw [← Matrix.mul_apply,← Matrix.mul_apply,h]

theorem clamp_inv (h : M*F = 1) {q : ℝ} (hq : F j i = -q) (hne : q ≠ 0) :
    (clamp M i j)⁻¹ = corrected F i j q := by
  apply Matrix.inv_eq_right_inv
  rw [clamp,Matrix.updateRow_mul]
  ext u v
  by_cases e : u = i
  · subst u
    rw [Matrix.updateRow_self,Matrix.vecMul]
    simp only [dotProduct,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    simp [corrected,hq]
    field_simp
    ring
  rw [Matrix.updateRow_ne e,corrected_product M F i j h,
    show (1 : SqR ι) u i = 0 by simp [e]]
  simp

end AH.Wick.Clock
