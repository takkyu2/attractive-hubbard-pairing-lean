module

public import Pairing.DriftSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing per-channel errors without a factor of the number of intervals -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Wick.Clock

variable {σ α : Type} [Fintype α] [LinearOrder α] [Fintype σ] [DecidableEq σ]
  (S : Finset α) (x y : α → σ) (u : σ → Bool) (w : α → ℝ)

omit [Fintype α] [LinearOrder α] in
theorem cardinal_channels :
    (∑ s, ∑ d, ((channel S x y s d).card : ℝ)) = S.card := by
  have hh (s d : σ) : ((channel S x y s d).card : ℝ) =
      ∑ i ∈ S, if y i = s ∧ x i = d then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  simp_rw [hh]
  conv_lhs =>
    arg 2
    ext s
    rw [sum_comm]
  rw [sum_comm]
  simp only [ite_and,← ite_sum_zero,sum_ite_eq,mem_univ,ite_true,sum_const,nsmul_eq_mul,mul_one]

theorem combine_drift (p : ℝ) (a : σ → ℝ) (b : σ → σ → ℝ)
    (hd : ∀ s, |stayBill S x y u w s - a s| ≤ (channel S x y s s).card * p^2 / 2)
    (he : ∀ s d, |returns S x y u w s d - b s d| ≤ (channel S x y s d).card * p^2 / 2) :
    |terms S x y u w - ((∑ s, a s) + ∑ s, ∑ d, b s d)| ≤ Fintype.card α * p^2 := by
  let c := fun s d => ((channel S x y s d).card:ℝ) * p^2 / 2
  have hc (s d) : 0 ≤ c s d := by unfold c; positivity
  have ht : ∑ s, ∑ d, c s d ≤ Fintype.card α * p^2 / 2 := by
    unfold c
    simp only [← sum_div,← sum_mul,cardinal_channels]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ S)) (sq_nonneg _)
  rw [by_channel,add_sub_add_comm,← sum_sub_distrib,← sum_sub_distrib]
  apply (abs_add_le _ _).trans
  rw [← add_halves ((Fintype.card α:ℝ) * p^2)]
  refine add_le_add ((abs_sum_le_sum_abs _ _).trans ?_) ((abs_sum_le_sum_abs _ _).trans ?_)
  · exact le_trans (sum_le_sum fun s _ => (hd s).trans
      (single_le_sum (f := c s) (fun d _ => hc s d) (mem_univ _))) ht
  apply le_trans _ ht
  refine sum_le_sum fun s _ => ?_
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => he s d)

end AH.Wick.Clock
