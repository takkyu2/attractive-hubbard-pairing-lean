module

public import Pairing.StackFocus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Center a one-plane observable on every nonempty sector -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Stack
open Function QXY.Ray Quotas

variable {K C E J Ω : Type} [Fintype K] [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → K × C} {k l : K} {η H B Z D : ℝ}
  {μ : Mean Ω} {idx : Ω → J} {curr : Ω → K × E → ℤ}

variable {P : Book (lift K u) (lift K v) p J} {j : J}

def average (P : Book (lift K u) (lift K v) p J) (j : J) (k : K)
    (f : (E → ℤ) → ℝ) := block P j k f / block P j k (fun _ => 1)
def noise (P : Book (lift K u) (lift K v) p J) (j : J) (k : K)
    (f : (E → ℤ) → ℝ) (t : E → ℤ) := f t - average P j k f

omit [Fintype J] [Fintype K] in
theorem shift_block (P : Book (lift K u) (lift K v) p J) (j : J) (k : K)
    (f : (E → ℤ) → ℝ) (v₀ : ℝ) :
    block P j k (fun t => f t-v₀) =
      block P j k f - block P j k (fun _ => 1)*v₀ := by
  simp only [block,weighted,mul_sub,sum_sub_distrib,mul_one,sum_mul]

omit [Fintype J] [Fintype K] in
theorem noise_zero (P : Book (lift K u) (lift K v) p J) (j : J) (k : K)
    (f : (E → ℤ) → ℝ) : block P j k (noise P j k f) = 0 := by
  unfold noise average
  rw [shift_block]
  by_cases he : (Route.sector u v (plane k (P.N j)) (plane k (P.D j))).Nonempty
  · have hp : 0 < block P j k (fun _ => 1) :=
      sum_pos (fun _ ht => mul_pos (Route.amount_sector ht) zero_lt_one) he
    rw [mul_div_cancel₀ _ hp.ne',sub_self]
  simp [block,weighted,not_nonempty_iff_eq_empty.mp he]

omit [Fintype J] in
theorem noise_part (P : Book (lift K u) (lift K v) p J) (j : J) (k : K)
    (f : (E → ℤ) → ℝ) : P.part none j (fun t => noise P j k f (plane k t)) = 0 := by
  rw [isolate,noise_zero,mul_zero]

end AH.Stack
