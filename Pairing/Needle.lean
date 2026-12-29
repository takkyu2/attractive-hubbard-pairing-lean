module

public import Pairing.JunctionBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # A single designated link of arbitrarily large weight has zero reverse block -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace


variable {m n : ℕ} (i : Fin (m+1)) (j : Fin (n+1)) (q : ℝ)

def needle : Matrix (Fin (m+1)) (Fin (n+1)) ℝ :=
  Matrix.of fun a b => if a = i ∧ b = j then q else 0

theorem needle_overlap : overlap (needle i j q) = q := by
  simp [needle,overlap,ite_and]

theorem needle_cross (a b) :
    crossed (needle i j q) a b = if a ≤ i ∧ j ≤ b then q else 0 := by
  rw [crossed,Matrix.mul_assoc,Matrix.mul_apply]
  simp only [Matrix.mul_apply,needle,Matrix.of_apply,ite_and,ite_mul,zero_mul]
  simp only [past,Matrix.of_apply]
  by_cases h : a ≤ i <;> by_cases k : j ≤ b <;> simp [h,k]

theorem needle_back (hq : 0 < q) (a : Fin (m+1)) (b : Fin n) :
    (unitMove (needle i j q))⁻¹ (Sum.inl a) (Sum.inr b.castSucc) = 0 := by
  rw [move_inv _ (by rw [needle_overlap]; exact hq.ne')]
  simp only [resol,fromBlocks_apply₁₂,Matrix.neg_apply,Matrix.one_apply,Sum.inr.injEq,
    ite_eq_right (Fin.castSucc_ne_last b).symm,add_zero,needle_cross,needle_overlap,
    Fin.le_last,Fin.zero_le,and_true,true_and]
  by_cases h : a ≤ i <;> by_cases k : j ≤ b.castSucc <;>
    simp [h,k,hq.ne']

def safeBack (H : Matrix (Fin (m+1)) (Fin (n+1)) ℝ) :=
  overlap H ≤ 1 ∨ ∃ a b, H = needle a b (overlap H)

theorem safeBack.bound {H : Matrix (Fin (m+1)) (Fin (n+1)) ℝ}
    (hb : safeBack H) (hn : ∀ i j, 0 ≤ H i j) (hq : 0 < overlap H)
    (a : Fin (m+1)) (b : Fin n) : |(unitMove H)⁻¹ (Sum.inl a) (Sum.inr b.castSucc)| ≤ 1 := by
  rcases hb with he|⟨i,j,he⟩
  · exact (back_bound H hn hq ..).trans he
  rw [he,needle_back i j _ hq,abs_zero]
  exact zero_le_one

end AH.Wick.Clock
