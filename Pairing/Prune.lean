module

public import Pairing.BoundedRead
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! # Remove exceptional rows and columns, paying only their total weight -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Rows
open GibbsTrace

variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : SqR ι) (S : Finset ι)

def keep := diagonal (fun i : ι => if i ∈ S then (1:ℝ) else 0)
def prune := keep S * A * keep S

theorem prune_entry (i j : ι) :
    prune A S i j = if i ∈ S ∧ j ∈ S then A i j else 0 := by
  rw [prune,keep,mul_diagonal,diagonal_mul]
  split_ifs <;> simp_all

theorem prune_det :
    (1 + prune A S).det = (1 + A * keep S).det := by
  have he : keep S * keep S = keep S := by
    rw [keep,diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp
  rw [prune,Matrix.mul_assoc,det_one_add_mul_comm,Matrix.mul_assoc,he]

variable {A B : SqR ι} {v b : ι → ℝ} {q : ℝ}

theorem remove (h : Rows B v b q) (ha : Controls A B) :
    |Real.log (1+A).det - Real.log (1+prune A S).det| ≤
      2 * ∑ j, v j * (if j ∈ S then 0 else b j) := by
  let X := A * keep S
  let Y := A-X
  have hx (i j : ι) : X i j = if j ∈ S then A i j else 0 := by
    simp [X,keep,mul_diagonal]
  have ht (t) (hs : t ∈ Set.Icc (0:ℝ) 1) : Controls (X + t • Y) B := by
    intro i j
    unfold Y
    rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,hx]
    split
    · simpa only [sub_self,mul_zero,add_zero] using ha i j
    rw [sub_zero,zero_add,abs_mul,abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (ha i j)
  have hy (i j : ι) : |Y i j| ≤ v i * (if j ∈ S then 0 else b j) := by
    unfold Y
    rw [Matrix.sub_apply,hx]
    split
    · simp
    rw [sub_zero]
    exact (ha i j).trans (h.each i j)
  have hu := h.shift_log X Y ht (f := fun j => if j ∈ S then 0 else b j)
    (fun j => by split; exact le_rfl; exact h.pb j) hy
  rw [add_assoc,show X + Y = A by unfold Y; abel] at hu
  rw [prune_det]
  exact hu

theorem normal_part {B₀ : SqR ι} {b₀ : ι → ℝ} {q₀ : ℝ}
    (h : Rows B v b q) (ha : Controls A B)
    (h₀ : Rows B₀ (fun _ => 1) b₀ q₀) (ha₀ : Controls (prune A S) B₀) :
    |Real.log (1+A).det - (prune A S).trace + (prune A S * prune A S).trace / 2| ≤
      2 * (∑ j, v j * (if j ∈ S then 0 else b j)) + 2*q₀^2 * ∑ j, b₀ j := by
  have he := add_le_add (remove S h ha) (h₀.cubic ha₀)
  simp only [one_mul] at he
  refine (le_of_eq ?_).trans ((abs_add_le ..).trans he)
  congr 1
  abel

end AH.Wick.Rows
