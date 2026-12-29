module

public import Pairing.TiePool
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Subset costs for defects at central binomial outputs -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Tie
open Function Tensor QXY.Ray

variable {E I : Type} [Fintype E] {e : E} {j : ℤ} {T S F : Finset E} {t y : E → ℤ}

variable (G : Dial E) (K : Kit I E)

namespace Dial

variable {q : ℝ}

theorem demand_le (ht : t ∈ base G.n) (hq : 3*G.δ ≤ q) (hs : Disjoint S (G.tailSet t)) :
    G.pool t (fun T => bit (S ⊆ T)) ≤ q^S.card := by
  apply le_of_mul_le_mul_left _ (G.weight_pos ht)
  rw [G.pay_pool ht,required_funds,weight,← prod_const,
    ← univ_inter S,← prod_ite_mem,← prod_mul_distrib,univ_inter]
  refine prod_le_prod₀ (fun _ _ => add_nonneg (G.defect_nn ..)
    (mul_nonneg (sum_nonneg fun _ _ => slice_nn ..) (bit_nn _))) ?_
  intro e _
  by_cases he : e ∈ S
  · rw [ite_eq_left he,bit_false (not_not.mpr he),mul_zero,add_zero,mul_comm]
    have hh : G.central e (t e) := by
      by_contra hn
      exact disjoint_left.mp hs he (mem_filter.mpr ⟨mem_univ _,hn⟩)
    exact (G.gap.interior G.sep hh).trans (mul_le_mul_of_nonneg_right hq (coeff_nn ..))
  rw [ite_eq_right he,bit_true he,mul_one,mul_one]
  exact (rest_add ..).le

theorem pool_le [DecidableEq E] (t : E → ℤ) (hq : 3*G.δ ≤ q) (S : Finset E) :
    G.pool t (fun T => bit (S ⊆ T \ G.tailSet t)) ≤ q^S.card := by
  have hp := G.gap.margin
  have hn : 0 ≤ q := by linarith
  by_cases hs : Disjoint S (G.tailSet t)
  · by_cases ht : t ∈ base G.n
    · exact (G.pool t).mono (fun T => bit_mono fun h => h.trans sdiff_subset) |>.trans
        (G.demand_le ht hq hs)
    rw [pool,dite_eq_right ht]
    change bit (S ⊆ (∅ : Finset E) \ G.tailSet t) ≤ _
    by_cases he : S = ∅
    · simp [he,bit]
    rw [bit_false (fun h => he (subset_empty.mp (h.trans sdiff_subset)))]
    exact pow_nonneg hn _
  have he (T : Finset E) : bit (S ⊆ T \ G.tailSet t) = 0 :=
    bit_false fun h => hs (Disjoint.mono_left h sdiff_disjoint)
  simp only [he,Mean.const]
  exact pow_nonneg hn _

end Dial
end AH.Tie
