module

public import Pairing.CubeAlarm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform probability bounds for the end obstructions -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic
open QXY QXY.Ray Function

variable {n r s l : ℕ} {x y z a b : Cell n}
  {A B C D P Q U V : Finset (Cell n)}

variable {c q ε g : ℝ} {Ω : Type} {μ : Mean Ω} {X : Ω → Finset (Cell n)}

theorem alarm_sum (hq : 0 ≤ q) (hh : growth*q ≤ 1/2) (a : Cell n) :
    ∑ P ∈ alarms a, q^P.card ≤ 2*(growth*q) := by
  have ha : ∀ P ∈ alarms a, P.card-1 ∈ range (Fintype.card (Cell n)+1) :=
    fun P _ => mem_range.mpr (Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (card_le_univ _)))
  rw [← sum_fiberwise_of_maps_to ha]
  have h₁ (l) (_ : l ∈ range (Fintype.card (Cell n)+1)) :
      ∑ P ∈ (alarms a).filter (fun P => P.card-1 = l), q^P.card ≤
      (1/2:ℝ)^l * (growth*q) := by
    have he : (alarms a).filter (fun P => P.card-1 = l) =
        (alarms a).filter fun P => P.card = l+1 := by
      ext P
      rw [mem_filter,mem_filter]
      refine and_congr_right fun hp => ?_
      have := card_pos.mpr (mem_filter.mp hp).2.1.1
      omega
    rw [he]
    refine (sum_le_sum (g := fun _ => q^(l+1)) (fun _ h => ?_)).trans ?_
    · rw [(mem_filter.mp h).2]
    rw [sum_const,nsmul_eq_mul]
    have hc : (((alarms a).filter (fun P => P.card = l+1)).card:ℝ) ≤ (growth:ℝ)^(l+1) := by
      exact_mod_cast alarm_count a (l+1)
    refine (mul_le_mul_of_nonneg_right hc (pow_nonneg hq _)).trans ?_
    rw [← mul_pow,pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh _) (by positivity)
  refine (sum_le_sum h₁).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (half_sum _) (by positivity)

theorem Sparse.alert_le (h : Sparse μ X c q) (hc : 0 ≤ c)
    (hq : 0 ≤ q) (hh : growth*q ≤ 1/2) (a : Cell n) :
    μ (fun o => bit (alert (X o) a)) ≤ c * (2*(growth*q)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (alarm_sum hq hh a) hc)
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum (fun P _ => h P))
  rw [← μ.total (fun P o => bit (P ⊆ X o))]
  refine μ.mono fun o => ?_
  by_cases ha : alert (X o) a
  · rw [bit_true ha]
    obtain ⟨P,hp,hs,he⟩ := ha
    refine le_trans (bit_true hs).ge ?_
    exact single_le_sum (f := fun P => bit (P ⊆ X o)) (fun _ _ => bit_nn _)
      (mem_filter.mpr ⟨mem_univ _,hp,he⟩)
  rw [bit_false ha]
  exact sum_nonneg fun _ _ => bit_nn _

end AH.Cubic
