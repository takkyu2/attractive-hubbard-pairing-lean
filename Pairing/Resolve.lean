module

public import Pairing.Majorant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A positive supersolution bounds the inverse and guarantees nonsingularity -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Resolves
open GibbsTrace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B W : SqR ι}

theorem unit (h : Resolves B W) (ha : Controls A B) : IsUnit (1 + A).det := by
  rw [isUnit_iff_ne_zero]
  intro hz
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have hm : ∀ i, |v i| ≤ ∑ j, B i j * |v j| := by
    rw [Matrix.add_mulVec,Matrix.one_mulVec] at he
    intro i
    rw [eq_neg_of_add_eq_zero_left he,Pi.neg_apply,abs_neg]
    conv_rhs => rw [← eq_neg_of_add_eq_zero_left he]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (ha i j) (abs_nonneg _)
  apply hv
  funext i
  exact abs_nonpos_iff.mp (h.contract ha.pos (fun i => |v i|) hm i)

theorem inverse (h : Resolves B W) (ha : Controls A B) : Controls (1+A)⁻¹ W := by
  let F := (1+A)⁻¹
  have he : F + A * F = 1 := by
    simpa only [F,Matrix.add_mul,one_mul] using Matrix.mul_nonsing_inv (1+A) (h.unit ha)
  have hf : Controls F (F.map abs) := fun i j => le_rfl
  have hg := Controls.one.sub (ha.mul hf)
  rw [← eq_sub_of_add_eq he] at hg
  intro i j
  apply sub_nonpos.mp
  refine h.contract ha.pos (fun k => |F k j| - W k j) ?_ i
  intro k
  have he := sub_le_sub (hg k j) (h.more k j)
  simpa only [Matrix.add_apply,Matrix.mul_apply,Matrix.map_apply,add_sub_add_left_eq_sub,
    mul_sub,sum_sub_distrib] using he

theorem small (hb : ∀ i j, 0 ≤ B i j) (hs : ∀ i j, 2 * (B*B) i j ≤ B i j) :
    Resolves B (1 + (2 : ℝ) • B) := by
  constructor
  · intro i j
    rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    exact add_nonneg (Controls.one.pos i j) (mul_nonneg (by norm_num) (hb i j))
  intro i j
  rw [Matrix.mul_add,Matrix.mul_smul,mul_one,Matrix.add_apply,Matrix.add_apply,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.smul_apply,smul_eq_mul]
  linarith only [hs i j]

theorem update (h : Resolves B W) (ha : Controls A B) :
    Controls ((1 + A)⁻¹ - 1) (W * B) := by
  have he := Matrix.nonsing_inv_mul (1 + A) (h.unit ha)
  rw [Matrix.mul_add,mul_one] at he
  rw [eq_neg_of_add_eq_zero_left (show ((1+A)⁻¹ - 1) + (1+A)⁻¹ * A = 0 by
    rw [sub_add_eq_add_sub,he,sub_self])]
  exact ((h.inverse ha).mul ha).neg

end AH.Wick.Resolves
