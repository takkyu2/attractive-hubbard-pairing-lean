module

public import Pairing.PileTicket
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Total error is bounded by the sum over nonempty local rims -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Panel.Collection
open Beacon


variable {C Ω : Type} [Fintype C] {d : ℕ} {K M : C → ℕ}
  {H Y x : ℝ} {B : C → Finset Ω} {κ : C → Type} [∀ c, Fintype (κ c)]

def allowance (d K M l s : ℕ) (H Y x : ℝ) :=
  2*(innerError d K M H Y x + (innerError d (K+l) M H Y x + ((s:ℝ)/Y^800)/2))

theorem inner_sum :
    innerError d (∑ c, K c) (∑ c, M c) H Y x =
      ∑ c, innerError d (K c) (M c) H Y x := by
  unfold innerError accuracy
  simp only [Nat.cast_sum,mul_sum,sum_mul,sum_div,sum_add_distrib]

theorem allowance_sum [DecidableEq Ω] (κ : C → Type) [∀ c, Fintype (κ c)] :
    allowance d (∑ c, K c) (∑ c, M c) (Fintype.card (Σ c, κ c))
      (univ.biUnion B).card H Y x ≤
      ∑ c, allowance d (K c) (M c) (Fintype.card (κ c)) (B c).card H Y x := by
  unfold allowance
  rw [Fintype.card_sigma,← sum_add_distrib,inner_sum,inner_sum,
    ← mul_sum,sum_add_distrib,sum_add_distrib,← sum_div,← sum_div,← Nat.cast_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add_right
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr card_biUnion_le

end AH.Sweep.Panel.Collection
