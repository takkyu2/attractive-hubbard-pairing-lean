module

public import Pairing.Junction
public import Pairing.LogSeries
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # A collection of unequal pin intervals and matched pairs -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace

variable {σ : Type} [Fintype σ] [LinearOrder σ]
  {J : σ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  (D : (i : σ) → SqR (J i))

def indexEquiv (i : σ) : J i ≃ {s : Sigma J // s.1 = i} where
  toFun u := ⟨⟨i,u⟩,rfl⟩
  invFun s := s.2 ▸ s.1.2
  left_inv _ := rfl
  right_inv s := by rcases s with ⟨⟨j,u⟩,rfl⟩; rfl

theorem joint_det : (blockDiagonal' D).det = ∏ i, (D i).det := by
  have h : BlockTriangular (blockDiagonal' D) Sigma.fst := by
    rintro ⟨i,a⟩ ⟨j,b⟩ hij
    exact blockDiagonal'_apply_ne D a b (ne_of_gt hij)
  rw [h.det_fintype]
  refine prod_congr rfl fun i _ => ?_
  rw [← Matrix.det_submatrix_equiv_self (indexEquiv i)]
  congr 1
  ext a b
  exact blockDiagonal'_apply_eq D i a b

theorem joint_inverse (h : ∀ i, (D i).det ≠ 0) :
    (blockDiagonal' D)⁻¹ = blockDiagonal' (fun i => (D i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.blockDiagonal'_mul]
  have h1 : (fun i => D i * (D i)⁻¹) = (1 : ∀ i, SqR (J i)) := by
    funext i
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (h i))
  rw [h1,blockDiagonal'_one]

def correction (H : SqR (Sigma J)) := blockDiagonal' (fun i => (D i)⁻¹) * H

theorem perturb_det (h : ∀ i, (D i).det ≠ 0) (H : SqR (Sigma J)) :
    (blockDiagonal' D + H).det = (∏ i, (D i).det) * (1 + correction D H).det := by
  have hu : IsUnit (blockDiagonal' D).det := by
    rw [joint_det,isUnit_iff_ne_zero]
    exact prod_ne_zero_iff.mpr (fun i _ => h i)
  have he : blockDiagonal' D + H = blockDiagonal' D * (1 + correction D H) := by
    rw [correction,← joint_inverse D h,Matrix.mul_add,mul_one,
      ← mul_assoc,Matrix.mul_nonsing_inv _ hu,one_mul]
  rw [he,Matrix.det_mul,joint_det]

theorem family_log (h : ∀ i, (D i).det ≠ 0) (H B W : SqR (Sigma J))
    (hc : Controls (correction D H) B) (hw : Resolves B W) :
    (blockDiagonal' D + H).det ≠ 0 ∧
    |Real.log (blockDiagonal' D + H).det - ∑ i, Real.log (D i).det -
      (correction D H).trace + (correction D H * correction D H).trace / 2| ≤
      (W*B*B*B).trace := by
  have ha := isUnit_iff_ne_zero.mp (hw.unit hc)
  have hp : (∏ i, (D i).det) ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => h i)
  rw [perturb_det D h]
  refine ⟨mul_ne_zero hp ha,?_⟩
  rw [Real.log_mul hp ha,Real.log_prod (fun i _ => h i),add_sub_cancel_left]
  exact hw.quadratic hc

end AH.Wick.Clock
