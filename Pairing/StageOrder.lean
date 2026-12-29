module

public import Pairing.SweepPositions
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Ordered pairs of gates in the same set of active stages -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Sweep.Panel

variable {N : ℕ} {X I : Type} [Fintype X] [Fintype I]

def pairs (B : Finset (Fin N)) (a b : Index X I) (w : ℝ) :=
  ∑ u ∈ B, ∑ v ∈ B, if gateSlot u a < gateSlot v b then w*w else 0

theorem count_pairs (B : Finset (Fin N)) (a b : Index X I) (w : ℝ) :
    |pairs B a b w - (w*B.card)^2/2| ≤ B.card * w^2/2 := by
  let f := fun u v : Fin N => if gateSlot u a < gateSlot v b then w*w else 0
  have hf (u v : Fin N) : |f u v + f v u - w^2| ≤ if u = v then w^2 else 0 := by
    rcases lt_trichotomy u v with h|rfl|h
    · simp [f,gateSlot,stamp_lt,h,h.ne,h.ne',h.not_gt,pow_two]
    · simp only [f,ite_true]
      split
      · rw [← pow_two,add_sub_cancel_right,abs_of_nonneg (sq_nonneg _)]
      rw [zero_add,zero_sub,abs_neg,abs_of_nonneg (sq_nonneg _)]
    simp [f,gateSlot,stamp_lt,h,h.ne,h.ne',h.not_gt,pow_two]
  have h₁ : |∑ u ∈ B, ∑ v ∈ B, (f u v + f v u - w^2)| ≤ B.card * w^2 := by
    apply (abs_sum_le_sum_abs _ _).trans
    have h₂ := sum_le_sum (s := B) fun u _ =>
      (abs_sum_le_sum_abs (fun v => f u v + f v u - w^2) B).trans
        (sum_le_sum (s := B) fun v _ => hf u v)
    apply h₂.trans
    simp [sum_ite_eq]
  have he : (∑ u ∈ B, ∑ v ∈ B, (f u v + f v u - w^2)) =
      2*(pairs B a b w - (w*B.card)^2/2) := by
    simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
    rw [sum_comm (f := fun u v => f v u)]
    change pairs B a b w + pairs B a b w - _ = _
    ring
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h₁
  linarith only [h₁]

end AH.Sweep.Panel
