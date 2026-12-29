module

public import Pairing.LowPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An exponential price for every specified missing category before conditioning -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Label.Low
open Function QXY.Ray


variable {I L : Type} [Fintype I] [Fintype L] {S : Finset L} {Q : L → ℝ}
  {F : I → L → ℝ} {K : I → ℝ} {G : I → L → Prop} {η m B T : ℝ}

def opportunities (G : I → L → Prop) (x : L) := ∑ i, bit (G i x)
def receipts (f : I → L) (x : L) := ∑ i, bit (f i = x)
def record (F : I → L → ℝ) (f : I → L) := ∏ i, F i (f i)

omit [Fintype L] in
theorem counted (f : I → L) (S : Finset L) :
    ∑ x ∈ S, receipts f x = ∑ i, bit (f i ∈ S) := by
  unfold receipts
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by simp [bit]

theorem moment (hp : ∀ i x, 0 ≤ F i x) (hq : ∀ i, ∑ x, F i x ≤ K i)
    (hb : ∀ i, ∀ x ∈ S, G i x → η * K i ≤ F i x) :
    ∑ f : I → L, record F f * Real.exp (-(∑ x ∈ S, receipts f x)) ≤
      (∏ i, K i) * Real.exp (-(η/2) * ∑ x ∈ S, opportunities G x) := by
  have he := prod_le_prod₀ (s := univ) (fun i _ => sum_nonneg
    (fun x _ => mul_nonneg (hp i x) (Real.exp_pos (-bit (x ∈ S))).le))
    (fun i _ => row (hp i) (hq i) (G i) (hb i))
  rw [Fintype.prod_sum,prod_mul_distrib,← Real.exp_sum,← mul_sum,sum_comm (s := univ) (t := S)] at he
  simp only [counted,record,← sum_neg_distrib,Real.exp_sum,← prod_mul_distrib]
  simpa only [opportunities,Real.exp_sum,← prod_mul_distrib] using he

end AH.Label.Low
