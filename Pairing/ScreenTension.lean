module

public import Pairing.Veil
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The whole exterior error from one weighted average -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Patch
open GibbsTrace

variable {ι κ σ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (A : SqR ι) (B : Matrix ι κ ℝ) (C : Matrix κ ι ℝ) (D : SqR κ)
  (A' : SqR τ) (B' : Matrix τ κ ℝ) (C' : Matrix κ τ ℝ)

theorem bounded (M M' : SqR σ) (r c : (ι ⊕ κ) ≃ σ) (r' c' : (τ ⊕ κ) ≃ σ)
    (hr : M.submatrix r c = fromBlocks A B C D)
    (hr' : M'.submatrix r' c' = fromBlocks A' B' C' D)
    (ha : A.det ≠ 0) (ha' : A'.det ≠ 0) (hm : M.det ≠ 0)
    (l v : κ → ℝ) (b : ℝ)
    (hp : Controls (load A B C - load A' B' C') (veil l v b))
    (Q : SqR κ) (hq : Controls (outside M r c) Q)
    (ht : 2 * (b * tension l v Q) ≤ 1) :
    M'.det ≠ 0 ∧
    |Real.log (M'.det^2/M.det^2) - Real.log (A'.det^2/A.det^2)| ≤ 4 * (b * tension l v Q) ∧
    (∀ i j, |outside M' r' c' i j - outside M r c i j| ≤
      2*b*(∑ x, Q i x * l x)*(∑ y, v y * Q y j)) := by
  obtain ⟨hw,hh,hl⟩ := veil_small l v b Q (hp.mul hq).pos ht
  obtain ⟨hn,he,hg⟩ := screened _ _ _ _ _ _ _ M M' r c r' c' hr hr' ha ha' hm _ _ _ hp hq hw
  refine ⟨hn,?_,?_⟩
  · rw [← div_pow,← div_pow,log_sq,log_sq,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [he,hl]
  intro i j
  refine (hg i j).trans ?_
  calc
    _ ≤ 2 * (Q * (veil l v b * Q)) i j := by
      rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
      refine sum_le_sum fun k _ => ?_
      rw [mul_left_comm 2]
      exact mul_le_mul_of_nonneg_left (hh k j) (hq.pos i k)
    _ = _ := by rw [veil_open]; ring

end AH.Wick.Patch
