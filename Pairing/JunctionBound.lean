module

public import Pairing.Junction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Elementwise bounds and the one singular arm of a matched change -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace

variable {m n : ℕ} (H : Matrix (Fin (m+1)) (Fin (n+1)) ℝ)
  (h : ∀ i j, 0 ≤ H i j) (hq : 0 < overlap H)

include h in
theorem crossed_le (i j) : crossed H i j ∈ Set.Icc (0:ℝ) (overlap H) := by
  rw [crossed_formula,overlap]
  constructor
  · exact sum_nonneg (fun u _ => sum_nonneg (fun v _ => by split <;> simp [h]))
  exact sum_le_sum (fun u _ => sum_le_sum (fun v _ => by split <;> simp [h]))

include h hq in
theorem fraction (i j) : crossed H i j / overlap H ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (crossed_le H h i j).1 hq.le,(div_le_one hq).mpr (crossed_le H h i j).2⟩

include hq in
theorem arm (i j) :
    (unitMove H)⁻¹ (Sum.inr i) (Sum.inl j) = 1 / overlap H := by
  rw [move_inv H hq.ne']
  simp [resol,past,Fin.le_last]

include h hq in
theorem left_bound (i j) : |(unitMove H)⁻¹ (Sum.inl i) (Sum.inl j)| ≤ 1 := by
  obtain ⟨hl,hu⟩ := fraction H h hq i (Fin.last n)
  rw [move_inv H hq.ne']
  simp only [resol,fromBlocks_apply₁₁,fromBlocks_apply₁₂,Matrix.neg_apply,
    Matrix.one_apply,reduceCtorEq,ite_false,add_zero,past,Matrix.of_apply,Fin.zero_le,
    ite_true,mul_one,neg_div]
  split <;> rw [abs_le] <;> constructor <;> linarith only [hl,hu]

include h hq in
theorem right_bound (i : Fin (n+1)) (j : Fin n) :
    |(unitMove H)⁻¹ (Sum.inr i) (Sum.inr j.castSucc)| ≤ 1 := by
  obtain ⟨hl,hu⟩ := fraction H h hq 0 j.castSucc
  rw [move_inv H hq.ne']
  simp only [resol,fromBlocks_apply₂₂,fromBlocks_apply₁₂,Matrix.neg_apply,
    Matrix.one_apply,Sum.inr.injEq,ite_eq_right (Fin.castSucc_ne_last j).symm,
    add_zero,past,Matrix.of_apply,Fin.le_last,ite_true,one_mul,neg_div]
  split <;> rw [abs_le] <;> constructor <;> linarith only [hl,hu]

include h hq in
theorem back_bound (i : Fin (m+1)) (j : Fin n) :
    |(unitMove H)⁻¹ (Sum.inl i) (Sum.inr j.castSucc)| ≤ overlap H := by
  obtain ⟨hl,hu⟩ := fraction H h hq i (Fin.last n)
  obtain ⟨hk,hm⟩ := crossed_le H h 0 j.castSucc
  obtain ⟨hr,hs⟩ := crossed_le H h i j.castSucc
  rw [move_inv H hq.ne']
  simp only [resol,fromBlocks_apply₁₂,Matrix.neg_apply,Matrix.one_apply,
    Sum.inr.injEq,ite_eq_right (Fin.castSucc_ne_last j).symm,add_zero,neg_mul_neg,
    mul_div_right_comm]
  rw [abs_le]
  constructor <;> linarith only [hr,hs,hm,mul_nonneg hl hk,mul_le_of_le_one_left hk hu]

end AH.Wick.Clock
