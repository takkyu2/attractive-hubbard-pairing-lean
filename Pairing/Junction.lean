module

public import Pairing.Segment
public import Pairing.Clamp
import Mathlib.Tactic.Ring

/-! # Matched pin changes have a determinant equal to the sum of allowed hop weights -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace

variable {m n : ℕ} (H : Matrix (Fin (m+1)) (Fin (n+1)) ℝ)

abbrev Joined (m n : ℕ) := Fin (m+1) ⊕ Fin (n+1)

def junction := fromBlocks (1 - step m) H 0 (1 - step n)

def overlap := ∑ i, ∑ j, H i j

def crossed := past m * H * past n

def resol := fromBlocks (past m) (-crossed H) 0 (past n)

def unitMove := clamp (junction H) (Sum.inr (Fin.last n)) (Sum.inl 0)

theorem junction_det : (junction H).det = 1 := by
  rw [junction,det_fromBlocks_zero₂₁,causal_det,causal_det,one_mul]

theorem junction_resol : junction H * resol H = 1 := by
  rw [junction,resol,fromBlocks_multiply]
  simp only [Matrix.zero_mul,Matrix.mul_zero,add_zero,neg_zero,zero_add,
    Matrix.mul_neg,crossed,← Matrix.mul_assoc,past_inverse,Matrix.one_mul,
    neg_add_cancel,fromBlocks_one]

theorem crossed_formula (i : Fin (m+1)) (j : Fin (n+1)) :
    crossed H i j = ∑ u, ∑ v, if i ≤ u ∧ v ≤ j then H u v else 0 := by
  rw [crossed,Matrix.mul_assoc,Matrix.mul_apply]
  simp only [Matrix.mul_apply,Finset.mul_sum,past,Matrix.of_apply]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  split_ifs <;> simp_all

theorem corner : resol H (Sum.inl 0) (Sum.inr (Fin.last n)) = -overlap H := by
  rw [resol,fromBlocks_apply₁₂,Matrix.neg_apply,crossed_formula]
  simp [Fin.le_last,overlap]

theorem move_det : (unitMove H).det = overlap H := by
  rw [unitMove,clamp_det _ _ _ _ (junction_resol H),corner,junction_det]
  ring

theorem move_inv (hq : overlap H ≠ 0) (i j : Joined m n) :
    (unitMove H)⁻¹ i j = resol H i j + resol H i (Sum.inr (Fin.last n)) *
    (resol H (Sum.inl 0) j + (1 : SqR (Joined m n)) (Sum.inr (Fin.last n)) j) / overlap H := by
  rw [unitMove,clamp_inv _ _ _ _ (junction_resol H) (corner H) hq]
  rfl

end AH.Wick.Clock
