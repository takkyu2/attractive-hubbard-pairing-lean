module

public import Pairing.CutOff
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrating exterior entries with the two crossing measures -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Patch
open GibbsTrace

variable {κ : Type} [Fintype κ] (l r : κ → ℝ) (b : ℝ) (Q : SqR κ)

def tension := ∑ i, l i * ∑ j, r j * Q j i

theorem veil_entry (i j : κ) :
    (veil l r b * Q) i j = b * l i * ∑ k, r k * Q k j := by
  simp only [Matrix.mul_apply,veil,Matrix.of_apply,Finset.mul_sum,mul_assoc]

theorem veil_trace : (veil l r b * Q).trace = b * tension l r Q := by
  simp only [Matrix.trace,Matrix.diag_apply,veil_entry,tension,Finset.mul_sum,mul_assoc]

theorem veil_square (i j : κ) :
    ((veil l r b * Q) * (veil l r b * Q)) i j =
      (b * tension l r Q) * (veil l r b * Q) i j := by
  rw [Matrix.mul_apply,← veil_trace,Matrix.trace,Finset.sum_mul]
  refine sum_congr rfl fun k _ => ?_
  simp only [Matrix.diag_apply,veil_entry]
  ring

variable [DecidableEq κ]

local notation "B₀" => (veil l r b * Q)

theorem veil_small (hn : ∀ i j, 0 ≤ B₀ i j) (ht : 2 * (b * tension l r Q) ≤ 1) :
    Resolves B₀ (1 + (2:ℝ) • B₀) ∧
    (∀ i j, ((1 + (2:ℝ) • B₀) * B₀) i j ≤ 2 * B₀ i j) ∧
    ((1 + (2:ℝ) • B₀) * B₀).trace ≤ 2 * (b * tension l r Q) := by
  have hs (i j) : 2 * (B₀ * B₀) i j ≤ B₀ i j := by
    rw [veil_square,← mul_assoc]
    exact mul_le_of_le_one_left (hn i j) ht
  have hu (i j) : ((1 + (2:ℝ) • B₀) * B₀) i j ≤ 2 * B₀ i j := by
    rw [Matrix.add_mul,one_mul,Matrix.smul_mul,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    linarith only [hs i j]
  refine ⟨Resolves.small hn hs,hu,?_⟩
  rw [← veil_trace,Matrix.trace,Matrix.trace,Finset.mul_sum]
  exact sum_le_sum fun i _ => hu i i

omit [DecidableEq κ] in
theorem veil_open (i j : κ) :
    (Q * B₀) i j = b * (∑ x, Q i x * l x) * (∑ y, r y * Q y j) := by
  rw [Matrix.mul_apply,Finset.mul_sum _ _ b,Finset.sum_mul]
  exact sum_congr rfl fun x _ => by rw [veil_entry]; ring

end AH.Wick.Patch
