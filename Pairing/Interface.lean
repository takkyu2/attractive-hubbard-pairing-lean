module

public import Pairing.Scatter
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Eliminate an invertible interior with independent row and column partitions -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Patch
open GibbsTrace

variable {ι κ σ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype σ] [DecidableEq σ]

theorem sq_perm (M : SqR σ) (r c : ι ≃ σ) :
    (M.submatrix r c).det ^ 2 = M.det ^ 2 := by
  change (Matrix.reindex r.symm c.symm M).det ^ 2 = _
  rw [Matrix.det_reindex,mul_pow]
  have hz (u : ℤˣ) : ((u.val : ℝ) ^ 2) = 1 := by
    have he : u.val ^ 2 = 1 := congrArg Units.val (Int.units_sq u)
    exact_mod_cast he
  rw [hz,one_mul]

variable (A : SqR ι) (B : Matrix ι κ ℝ) (C : Matrix κ ι ℝ) (D : SqR κ)

def load := C * A⁻¹ * B
def reduced := D - load A B C

theorem split_det (ha : A.det ≠ 0) :
    (fromBlocks A B C D).det = A.det * (reduced A B C D).det := by
  let _ := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr ha)
  rw [Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv]
  rfl

theorem exterior_inverse (ha : A.det ≠ 0)
    (hm : (fromBlocks A B C D).det ≠ 0) :
    ((fromBlocks A B C D)⁻¹).toBlocks₂₂ = (reduced A B C D)⁻¹ := by
  let M := fromBlocks A B C D
  have hi := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hm)
  have hc : (M⁻¹).toBlocks₂₁ * A + (M⁻¹).toBlocks₂₂ * C = 0 ∧
      (M⁻¹).toBlocks₂₁ * B + (M⁻¹).toBlocks₂₂ * D = 1 := by
    rw [← fromBlocks_toBlocks M⁻¹] at hi
    unfold M at hi
    rw [fromBlocks_multiply,← fromBlocks_one,fromBlocks_inj] at hi
    exact hi.2.2
  have hd := congrArg (fun N : Matrix κ ι ℝ => N * A⁻¹ * B) hc.1
  rw [Matrix.add_mul,Matrix.add_mul,Matrix.zero_mul,Matrix.zero_mul,
    Matrix.mul_assoc _ A,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),
    Matrix.mul_one] at hd
  symm
  apply Matrix.inv_eq_left_inv
  change (M⁻¹).toBlocks₂₂ * (D - C * A⁻¹ * B) = 1
  rw [Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,
    (eq_neg_of_add_eq_zero_right hd),sub_neg_eq_add,add_comm]
  exact hc.2

theorem change_exterior (M : SqR σ) (r c : (ι ⊕ κ) ≃ σ)
    (hr : M.submatrix r c = fromBlocks A B C D)
    (ha : A.det ≠ 0) (hm : M.det ≠ 0) :
    M⁻¹.submatrix (c ∘ Sum.inr) (r ∘ Sum.inr) = (reduced A B C D)⁻¹ := by
  have hn : (fromBlocks A B C D).det ≠ 0 := by
    intro h
    have he := sq_perm M r c
    rw [hr,h,zero_pow (by decide : 2 ≠ 0)] at he
    exact (pow_ne_zero _ hm) he.symm
  rw [← exterior_inverse A B C D ha hn,← hr,Matrix.inv_submatrix_equiv]
  rfl

end AH.Wick.Patch
