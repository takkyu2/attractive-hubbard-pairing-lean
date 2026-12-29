module

public import Pairing.Shield
public import Pairing.MixedLog
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Control of the exterior correction and of the exterior Green function -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Patch
open GibbsTrace

variable {ι κ σ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (A : SqR ι) (B : Matrix ι κ ℝ) (C : Matrix κ ι ℝ) (D : SqR κ)
  (A' : SqR τ) (B' : Matrix τ κ ℝ) (C' : Matrix κ τ ℝ)

theorem log_sq (u : ℝ) : Real.log (u^2) = 2 * Real.log u := by
  simp [Real.log_pow]

def outside (M : SqR σ) (r c : (ι ⊕ κ) ≃ σ) :=
  M⁻¹.submatrix (c ∘ Sum.inr) (r ∘ Sum.inr)

theorem screened (M M' : SqR σ) (r c : (ι ⊕ κ) ≃ σ) (r' c' : (τ ⊕ κ) ≃ σ)
    (hr : M.submatrix r c = fromBlocks A B C D)
    (hr' : M'.submatrix r' c' = fromBlocks A' B' C' D)
    (ha : A.det ≠ 0) (ha' : A'.det ≠ 0) (hm : M.det ≠ 0)
    (P Q W : SqR κ) (hp : Controls (load A B C - load A' B' C') P)
    (hq : Controls (outside M r c) Q) (hw : Resolves (P*Q) W) :
    M'.det ≠ 0 ∧
    |Real.log (M'.det/M.det) - Real.log (A'.det/A.det)| ≤ (W*(P*Q)).trace ∧
    Controls (outside M' r' c' - outside M r c) (Q * (W * (P * Q))) := by
  let X := load A B C - load A' B' C'
  let G := outside M r c
  have hg : G = (reduced A B C D)⁻¹ := change_exterior A B C D M r c hr ha hm
  have hz : (1 + X * G).det ≠ 0 := isUnit_iff_ne_zero.mp (hw.unit (hp.mul hq))
  have he : (M'.det / M.det)^2 = (A'.det / A.det)^2 * (1 + X * G).det^2 :=
    shielding A B C D A' B' C' M M' r c r' c' hr hr' ha ha' hm
  have hn : M'.det ≠ 0 := by
    intro h
    rw [h,zero_div,zero_pow (by decide : 2 ≠ 0)] at he
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero ha' ha)) (pow_ne_zero _ hz) he.symm
  refine ⟨hn,?_,?_⟩
  · have hh := congrArg Real.log he
    rw [Real.log_mul (pow_ne_zero _ (div_ne_zero ha' ha)) (pow_ne_zero _ hz),
      log_sq,log_sq,log_sq] at hh
    rw [show Real.log (M'.det/M.det) - Real.log (A'.det/A.det) =
      Real.log (1+X*G).det by linarith only [hh]]
    exact hw.log (hp.mul hq)
  have hu : (reduced A B C D).det ≠ 0 := by
    have h := sq_perm M r c
    rw [hr,split_det _ _ _ _ ha] at h
    intro hx
    rw [hx,mul_zero,zero_pow (by decide : 2 ≠ 0)] at h
    exact pow_ne_zero _ hm h.symm
  have hv : reduced A' B' C' D = (1 + X*G) * reduced A B C D := by
    rw [Matrix.add_mul,one_mul,mul_assoc,hg,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hu),
      mul_one]
    unfold X reduced
    abel
  have ht : outside M' r' c' = G * (1+X*G)⁻¹ := by
    rw [outside,change_exterior A' B' C' D M' r' c' hr' ha' hn,hv,Matrix.mul_inv_rev,← hg]
  rw [ht]
  simpa only [Matrix.mul_one,Matrix.mul_sub] using hq.mul (hw.update (hp.mul hq))

end AH.Wick.Patch
