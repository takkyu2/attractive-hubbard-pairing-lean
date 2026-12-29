module

public import Pairing.LowMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Shortage events on their actual support, including zero row weights -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Label.Low
open Function QXY.Ray

variable {I L : Type} [Fintype I] [Fintype L] {S : Finset L} {Q : L → ℝ}
  {F : I → L → ℝ} {K : I → ℝ} {G : I → L → Prop} {η m B T : ℝ}

def price (η B T : ℝ) := Real.exp (T-η/2*B)

theorem bill (hp : ∀ i x, 0 ≤ F i x) (hq : ∀ i, ∑ x, F i x ≤ K i)
    (hb : ∀ i, ∀ x ∈ S, G i x → η * K i ≤ F i x) (hη : 0 ≤ η)
    (A : (I → L) → Prop)
    (ha : ∀ f, record F f ≠ 0 → A f → ∀ x ∈ S, B ≤ opportunities G x ∧ receipts f x ≤ T) :
    (∑ f, record F f * bit (A f)) ≤ price η B T ^ S.card * ∏ i, K i := by
  have hk (i) : 0 ≤ K i := (sum_nonneg (fun x _ => hp i x)).trans (hq i)
  have he : 0 ≤ ∏ i, K i := prod_nonneg fun _ _ => hk _
  by_cases h : ∃ f, record F f ≠ 0 ∧ A f
  · obtain ⟨f,hf,hh⟩ := h
    have hg := sum_le_sum (fun x hx => (ha f hf hh x hx).1)
    rw [sum_const,nsmul_eq_mul] at hg
    have hc (g) (_ : g ∈ (univ : Finset (I → L))) :
        record F g * bit (A g) ≤ Real.exp (S.card*T) *
          (record F g * Real.exp (-(∑ x ∈ S, receipts g x))) := by
      by_cases hz : record F g = 0
      · simp [hz]
      have hr : 0 ≤ record F g := prod_nonneg fun _ _ => hp ..
      by_cases ham : A g
      · have hh' := sum_le_sum (fun x hx => (ha g hz ham x hx).2)
        rw [sum_const,nsmul_eq_mul] at hh'
        rw [bit_true ham,mul_one,mul_left_comm,← Real.exp_add]
        exact le_mul_of_one_le_right hr (Real.one_le_exp_iff.mpr (by linarith))
      rw [bit_false ham,mul_zero]
      positivity
    refine (sum_le_sum hc).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (moment hp hq hb) (by positivity)).trans ?_
    rw [mul_left_comm,← Real.exp_add,price,mul_comm (Real.exp _ ^ _),← Real.exp_nat_mul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) he
    linarith [mul_le_mul_of_nonneg_left hg hη]
  have hz : ∀ f : I → L, record F f * bit (A f) = 0 := by
    intro f
    by_cases ha : record F f = 0
    · rw [ha,zero_mul]
    rw [bit_false (fun hh => h ⟨f,ha,hh⟩),mul_zero]
  rw [sum_eq_zero (fun f _ => hz f)]
  unfold price; positivity

end AH.Label.Low
