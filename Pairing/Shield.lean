module

public import Pairing.Interface
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Exact comparison with the old exterior Green function -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Patch
open GibbsTrace

variable {ι κ σ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (A : SqR ι) (B : Matrix ι κ ℝ) (C : Matrix κ ι ℝ) (D : SqR κ)
  (A' : SqR τ) (B' : Matrix τ κ ℝ) (C' : Matrix κ τ ℝ)

theorem compare_reduced (E F : SqR κ) (he : E.det ≠ 0) :
    F.det = E.det * (1 + (F - E) * E⁻¹).det := by
  have h : F = (1 + (F - E) * E⁻¹) * E := by
    rw [Matrix.add_mul,one_mul,mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr he),
      mul_one,add_sub_cancel]
  conv_lhs => rw [h,det_mul,mul_comm]

theorem shielding (M M' : SqR σ) (r c : (ι ⊕ κ) ≃ σ) (r' c' : (τ ⊕ κ) ≃ σ)
    (hr : M.submatrix r c = fromBlocks A B C D)
    (hr' : M'.submatrix r' c' = fromBlocks A' B' C' D)
    (ha : A.det ≠ 0) (ha' : A'.det ≠ 0) (hm : M.det ≠ 0) :
    (M'.det / M.det) ^ 2 =
      (A'.det / A.det) ^ 2 * (1 + (load A B C - load A' B' C') *
        M⁻¹.submatrix (c ∘ Sum.inr) (r ∘ Sum.inr)).det ^ 2 := by
  rw [change_exterior A B C D M r c hr ha hm]
  have h₀ := sq_perm M r c
  have h₁ := sq_perm M' r' c'
  rw [hr,split_det _ _ _ _ ha] at h₀
  rw [hr',split_det _ _ _ _ ha'] at h₁
  have he : (reduced A B C D).det ≠ 0 := by
    intro h
    rw [h,mul_zero,zero_pow (by decide : 2 ≠ 0)] at h₀
    exact pow_ne_zero _ hm h₀.symm
  have hf := compare_reduced _ (reduced A' B' C' D) he
  rw [show reduced A' B' C' D - reduced A B C D = load A B C - load A' B' C' by
    unfold reduced; abel] at hf
  rw [div_pow,← h₁,← h₀,hf]
  field_simp

theorem unchanged_load (M M' : SqR σ) (r c : (ι ⊕ κ) ≃ σ) (r' c' : (τ ⊕ κ) ≃ σ)
    (hr : M.submatrix r c = fromBlocks A B C D)
    (hr' : M'.submatrix r' c' = fromBlocks A' B' C' D)
    (ha : A.det ≠ 0) (ha' : A'.det ≠ 0) (hm : M.det ≠ 0)
    (he : load A B C = load A' B' C') :
    (M'.det / M.det) ^ 2 = (A'.det / A.det) ^ 2 := by
  rw [shielding A B C D A' B' C' M M' r c r' c' hr hr' ha ha' hm,he,
    sub_self,zero_mul,add_zero,det_one,one_pow,mul_one]

end AH.Wick.Patch
