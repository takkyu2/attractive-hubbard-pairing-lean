module

public import Pairing.Exposure
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A positive test vector with a volume-independent cost per observed site -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census

variable {X I J : Type} [Fintype X] [Fintype J] [AddCommGroup X] [Fintype I] [Nonempty I]
  (e : J ↪ X) (δ : I → X) (z : Fock J) {r : ℝ}

def shieldWeight (r : ℝ) := r ^ cover e δ z

theorem jump_step (hr : 0 < r) (hr' : r ≤ 1) (s : Bool) (a : Arc X I) :
    ∑ w, allowed e δ z w s a * shieldWeight e δ w r ≤
      ((∑ j, incidence δ (e j) a)*r + exposure e δ z a/r) * shieldWeight e δ z r := by
  have hn := exposure_nn e δ z a
  have hj : 0 ≤ ∑ j, incidence δ (e j) a := sum_nonneg (fun _ _ => incidence_nn ..)
  have hz : 0 < shieldWeight e δ z r := by unfold shieldWeight; positivity
  by_cases ha : ∃ w, z ≠ w ∧ agrees e z w s (dst δ a) (src δ a)
  · obtain ⟨w,hw,h⟩ := ha
    rw [sum_eq_single_of_mem w (mem_univ _)]
    · rw [allowed,ite_eq_left (And.intro hw h),one_mul]
      by_cases he : adjacent e δ z a
      · apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
          (mul_nonneg hj hr.le)) hz.le)
        rw [div_mul_eq_mul_div,le_div_iff₀ hr]
        apply le_trans _ (le_mul_of_one_le_left hz.le (exposed e δ z he))
        rw [shieldWeight,shieldWeight,← pow_succ]
        exact pow_le_pow_of_le_one hr.le hr' (drop_le_one e δ h)
      obtain ⟨j,hj⟩ := must_change e h hw
      have hh : touches δ (e j) a := by
        by_contra hh
        exact hj (by simp [Wire.pin,show dst δ a ≠ e j from fun h => hh (Or.inl h.symm),
          show src δ a ≠ e j from fun h => hh (Or.inr h.symm)])
      have hi := (touch_rate δ hh).trans (single_le_sum (fun k _ => incidence_nn δ (e k) a) (mem_univ j))
      apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
        (div_nonneg hn hr.le)) hz.le)
      rw [mul_assoc]
      apply le_trans _ (le_mul_of_one_le_left (mul_nonneg hr.le hz.le) hi)
      rw [shieldWeight,shieldWeight,mul_comm r,← pow_succ]
      exact pow_le_pow_of_le_one hr.le hr' (rises e δ h hw he)
    intro v _ hv
    have he : allowed e δ z v s a = 0 := ite_eq_right (fun k => hv (matches_unique e k.2 h))
    rw [he,zero_mul]
  have h (w) : allowed e δ z w s a = 0 := ite_eq_right (fun k => ha ⟨w,k⟩)
  simp only [h,zero_mul,sum_const_zero]
  positivity

theorem jump_test (hr : 0 < r) (hr' : r ≤ 1) :
    ∑ w, moves e δ z w * shieldWeight e δ w r ≤
    (8*Fintype.card I*Fintype.card J*r + 64*(Fintype.card I:ℝ)^2*(odd z).card/r) *
      shieldWeight e δ z r := by
  have he := sum_le_sum (s := univ) fun a _ =>
    add_le_add (jump_step e δ z hr hr' false a) (jump_step e δ z hr hr' true a)
  simp only [moves,Finset.sum_mul,add_mul,sum_add_distrib] at *
  rw [sum_comm (s := (univ : Finset (Fock J))) (t := (univ : Finset (Arc X I))),
      sum_comm (s := (univ : Finset (Fock J))) (t := (univ : Finset (Arc X I)))]
  apply he.trans
  have hh : ∑ a, ∑ j, incidence δ (e j) a = Fintype.card J * (4*(Fintype.card I:ℝ)) := by
    rw [sum_comm]
    simp only [incidence_mass,sum_const,card_univ,nsmul_eq_mul]
  simp only [← Finset.sum_mul,← Finset.sum_div,hh,total_exposure]
  exact le_of_eq (by ring)

end AH.Census
