module

public import Pairing.ListPins
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Paying for the rare edges under the two different normalizations -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Label
open Function QXY.Ray Quotas


variable {C E J Ω : Type} [Fintype C] [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → C} {η Z B H : ℝ} {m k : ℕ} {z : Bool}
  {μ : Mean Ω}

namespace Plan

variable {L : Plan u v p η J} {x : Ω → L.Out}

def bad (L : Plan u v p η J) (B : ℝ) (m k : ℕ) (R : Finset E)
    (j : L.Key) (t : E → ℤ) :=
  bit (R ⊆ starved u v j.2 B m k t) * bit (L.pinned j)

theorem Samples.closed_tail (h : L.Samples μ x Z) (hz : 0 < Z) (B : ℝ) (m k : ℕ) (R : Finset E) :
    L.book.sum none (L.bad B m k R) ≤ Z * (2*Low.price η B (k+(m:ℝ)))^R.card := by
  rw [← h.observed (L.bad B m k R)]
  refine mul_le_mul_of_nonneg_left (le_trans (μ.mono ?_) (h.tail hz B m k R)) hz.le
  exact fun _ => mul_le_of_le_one_right (bit_nn _) (bit_le _)

theorem open_tail (L : Plan u v p η J) (z : Bool) (B : ℝ) (m k : ℕ) (R : Finset E) :
    L.book.sum (some z) (L.bad B m k R) ≤
      L.openSum z * (2*Low.price η B (k+(m:ℝ)))^R.card := by
  rw [merge,openSum,sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (L.nn j)
  have hh := (L.terms j).open_le z (fun a t => L.bad B m k R ⟨j,a⟩ t)
    (fun _ _ => mul_nonneg (bit_nn _) (bit_nn _))
    (fun _ hn _ => by simp only [bad,pinned,bit_false hn,mul_zero])
  apply hh.trans
  rw [broken,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [total,sum_mul]
  refine sum_le_sum fun r _ => ?_
  rw [mul_comm]
  refine le_trans ?_ ((L.terms j).starving (cut i z) r B m k R)
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_
    (mass_nn _ _ _ _ _ (L.terms j).pos ..)
  exact mul_le_of_le_one_right (bit_nn _) (bit_le _)

theorem openSum_nn (L : Plan u v p η J) (z : Bool) : 0 ≤ L.openSum z :=
  (L.book.made_nn L.pinned z).trans (L.upper z)

end Plan
end AH.Label
