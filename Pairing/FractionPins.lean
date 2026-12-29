module

public import Pairing.CountPins
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Time lost to all the clocks, including unobserved ones, tends to zero -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Sweep
open Records

variable {X I : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  (δ : I → X) (t μ : ℝ) (i : I) {U β ε : ℝ}

def lost {n : ℕ} (T : Record X n) := dt n * (occupiedSteps T).card

theorem few_pins (hU : 0 < U) (hβ : 0 < β) :
    Tendsto (fun N => ∑ T : Record X N,
      lost T * (mass U β T * (spacetime δ t U μ β i T).det^2)) atTop (𝓝 0) := by
  have ht := (Wire.dt_zero.mul_const (Real.exp (β*U*Fintype.card X))).mul
    (grid_partition δ t (2*U) (μ-U/2) β i)
  rw [zero_mul,zero_mul] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [mass_nonneg X hU.le hβ.le] with N h
    exact sum_nonneg fun T _ => mul_nonneg (by unfold lost dt; positivity)
      (mul_nonneg (h T) (sq_nonneg _))
  filter_upwards [mass_nonneg X hU.le hβ.le,pay_count X hU hβ] with N h hp
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro T _
  have hv : ((occupiedSteps T).card:ℝ) ≤ 2^(occupiedSteps T).card := by
    exact_mod_cast (Nat.lt_two_pow_self (n := (occupiedSteps T).card)).le
  have he := (mul_le_mul_of_nonneg_right hv (h T)).trans (hp T)
  rw [same_grid]
  unfold lost
  simp only [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold dt; positivity)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right he
    (sq_nonneg (spacetime δ t U μ β i T).det)

theorem loss_tail (hU : 0 < U) (hβ : 0 < β) {z : ℝ} (hz : 0 < z) (hε : 0 < ε) :
    ∀ᶠ N in atTop,
      (∑ T : Record X N, if z ≤ lost T then
        mass U β T * (spacetime δ t U μ β i T).det^2 else 0) ≤ ε := by
  filter_upwards [mass_nonneg X hU.le hβ.le,(few_pins δ t μ i hU hβ).eventually
    (ge_mem_nhds (mul_pos hz hε))] with N h hh
  apply le_of_mul_le_mul_left _ hz
  rw [Finset.mul_sum]
  apply le_trans _ hh
  exact sum_le_sum fun T _ => by
    have he := mul_nonneg (h T) (sq_nonneg (spacetime δ t U μ β i T).det)
    split
    · rename_i hx
      exact mul_le_mul_of_nonneg_right hx he
    rw [mul_zero]
    exact mul_nonneg (by unfold lost dt; positivity) he

end AH.Sweep
