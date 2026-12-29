module

public import Pairing.PinProduct
public import Pairing.JunctionBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Compress an arbitrary family of residual hops to their own indices -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  (D : SqR ι) (x y : α → ι) (w : α → ℝ)

def insertHops := D + ((gather y)ᵀ * diagonal w) * gather x

def links := D⁻¹.submatrix x y

def transport := links D x y * diagonal w

theorem links_eq : gather x * D⁻¹ * ((gather y)ᵀ * diagonal w) = transport D x y w := by
  rw [← Matrix.mul_assoc,compression]
  rfl

theorem insert_det (h : D.det ≠ 0) :
    (insertHops D x y w).det = D.det * (1 + transport D x y w).det := by
  rw [insertHops,Matrix.det_add_mul _ _ (isUnit_iff_ne_zero.mpr h),links_eq]

theorem entry (i j : α) :
    transport D x y w i j = D⁻¹ (x i) (y j) * w j :=
  Matrix.mul_diagonal _ _ _ _

theorem linear_cost :
    (transport D x y w).trace = ∑ i, D⁻¹ (x i) (y i) * w i := by
  simp only [Matrix.trace,Matrix.diag_apply,entry]

theorem quadratic_cost :
    (transport D x y w * transport D x y w).trace =
    ∑ i, ∑ j, D⁻¹ (x i) (y j) * D⁻¹ (x j) (y i) * (w i * w j) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,entry]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem insert_green (h : D.det ≠ 0) (h' : (1 + transport D x y w).det ≠ 0) :
    (insertHops D x y w)⁻¹ = D⁻¹ -
      D⁻¹ * ((gather y)ᵀ * diagonal w) * (1 + transport D x y w)⁻¹ * gather x * D⁻¹ := by
  let U := (gather y)ᵀ * diagonal w
  have hf := Matrix.mul_nonsing_inv D (isUnit_iff_ne_zero.mpr h)
  have hr := transmission D D⁻¹ U (gather x) hf (by unfold U; rw [links_eq]; exact h')
  change _ = D⁻¹ - D⁻¹ * U * _ * _ * _
  have hg : gather x * D⁻¹ * U = transport D x y w := links_eq ..
  rw [hg,← insertHops] at hr
  have hu := Matrix.nonsing_inv_mul (insertHops D x y w)
    (isUnit_iff_ne_zero.mpr (by rw [insert_det _ _ _ _ h]; exact mul_ne_zero h h'))
  have he := congrArg (fun X : SqR ι => X * D⁻¹) hu
  change (insertHops D x y w)⁻¹ * (D + U * gather x) * D⁻¹ = _ at he
  rw [Matrix.mul_add,Matrix.add_mul,mul_assoc _ D,hf,mul_one,← Matrix.mul_assoc _ U,hr,one_mul] at he
  exact eq_sub_of_add_eq he

theorem insert_log (h : D.det ≠ 0) (B W : SqR α)
    (hc : Controls (transport D x y w) B) (hw : Resolves B W) :
    (insertHops D x y w).det ≠ 0 ∧
    |Real.log (insertHops D x y w).det - Real.log D.det - (∑ i, D⁻¹ (x i) (y i) * w i) +
      (∑ i, ∑ j, D⁻¹ (x i) (y j) * D⁻¹ (x j) (y i) * (w i * w j))/2| ≤
      (W*B*B*B).trace := by
  have hu := isUnit_iff_ne_zero.mp (hw.unit hc)
  rw [insert_det _ _ _ _ h,Real.log_mul h hu,add_sub_cancel_left,← linear_cost,← quadratic_cost]
  exact ⟨mul_ne_zero h hu,hw.quadratic hc⟩

end AH.Wick.Clock
