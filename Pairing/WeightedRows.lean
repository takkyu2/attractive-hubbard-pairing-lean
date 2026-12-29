module

public import Pairing.LogSeries
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Row control with a weight on each hop and no lower bound on the time mesh -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick
open GibbsTrace

variable {ι : Type} [Fintype ι]

structure Rows (B : SqR ι) (v b : ι → ℝ) (q : ℝ) : Prop where
  pos : ∀ i j, 0 ≤ B i j
  pv : ∀ i, 0 < v i
  pb : ∀ i, 0 ≤ b i
  pq : 0 ≤ q
  small : 2*q ≤ 1
  total : ∀ i, ∑ j, B i j * v j ≤ q * v i
  each : ∀ i j, B i j ≤ v i * b j

namespace Rows
variable {A B : SqR ι} {v b : ι → ℝ} {q : ℝ}

def tensor (v b : ι → ℝ) (s : ℝ) : SqR ι := Matrix.of fun i j => s * v i * b j

theorem grow (h : Rows B v b q) {P : SqR ι} {s : ℝ}
    (hs : 0 ≤ s) (hp : ∀ i j, P i j ≤ s * v i * b j) (i j : ι) :
    (B * P) i j ≤ q * s * v i * b j := by
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ k, B i k * (s * v k * b j) :=
      sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hp k j) (h.pos i k))
    _ = (∑ k, B i k * v k) * (s * b j) := by
      rw [Finset.sum_mul]
      exact sum_congr rfl fun k _ => by ring
    _ ≤ (q * v i) * (s * b j) := mul_le_mul_of_nonneg_right (h.total i) (mul_nonneg hs (h.pb j))
    _ = _ := by ring

variable [DecidableEq ι]

theorem kernel (h : Rows B v b q) (i j : ι) :
    (B * (1 + tensor v b 2)) i j ≤ 2 * v i * b j := by
  rw [Matrix.mul_add,mul_one,Matrix.add_apply]
  have he := h.grow (P := tensor v b 2) (s := 2) (by norm_num) (fun _ _ => le_rfl) i j
  have hu := mul_le_mul_of_nonneg_right h.small (mul_nonneg (h.pv i).le (h.pb j))
  linarith only [he,h.each i j,hu]

theorem resolves (h : Rows B v b q) : Resolves B (1 + tensor v b 2) := by
  constructor
  · intro i j
    exact add_nonneg (Controls.one.pos i j)
      (mul_nonneg (mul_nonneg (by norm_num) (h.pv i).le) (h.pb j))
  exact fun i j => add_le_add le_rfl (h.kernel i j)

theorem nonsingular (h : Rows B v b q) (ha : Controls A B) :
    (1 + A).det ≠ 0 := isUnit_iff_ne_zero.mp (h.resolves.unit ha)

theorem cubic (h : Rows B v b q) (ha : Controls A B) :
    |Real.log (1+A).det - A.trace + (A*A).trace/2| ≤
      2*q^2 * ∑ i, v i * b i := by
  refine (h.resolves.quadratic ha).trans ?_
  rw [Matrix.mul_assoc,Matrix.mul_assoc (1+tensor v b 2),Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc,Matrix.trace,Matrix.diag_apply,Finset.mul_sum]
  have hq := h.pq
  have hx := h.grow (by positivity) h.kernel
  refine sum_le_sum fun i _ => (h.grow (by positivity) hx i i).trans_eq ?_
  ring

end Rows
end AH.Wick
