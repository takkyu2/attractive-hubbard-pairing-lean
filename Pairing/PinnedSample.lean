module

public import Pairing.LiveAmplitude
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Passing from projected clock tests to arbitrary observables of the entire tape -/

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
namespace AH.Census.Group
open Records

variable {X I J : Type} [Fintype X] [Fintype I] [AddCommGroup X]
  (δ : I → X) (t U μ β : ℝ) (i : I)

def fullSample {N : ℕ} (f : Record X N → ℝ) :=
  ∑ T, f T * (mass U β T * (Sweep.spacetime δ t U μ β i T).det^2)

variable {U β} {z ε : ℝ}

theorem restrict_test (hU : 0 < U) (hβ : 0 < β) (hz : 0 < z) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (n : ℕ) (_ : N = side n)
      (e : J ↪ X) (S : Finset (Coord n)) (P : Tape n J → Prop)
      (f : Record X (side n) → ℝ),
      (∀ T, f T ≤ 1) →
      (∀ T, 0 < f T → Sweep.lost T < z → P (readout (shown e S) T)) →
      fullSample δ t U μ β i f ≤
        sample e S δ t U μ β i (fun R => if P R then 1 else 0) + ε := by
  filter_upwards [mass_nonneg X hU.le hβ.le,Sweep.loss_tail δ t μ i hU hβ hz hε]
    with N hn hh n he e S P f hf h
  subst N
  apply le_trans _ (add_le_add le_rfl hh)
  rw [fullSample,sample,← sum_add_distrib]
  apply sum_le_sum
  intro T _
  have hx := mul_nonneg (hn T) (sq_nonneg (Sweep.spacetime δ t U μ β i T).det)
  by_cases hl : z ≤ Sweep.lost T
  · rw [ite_eq_left hl]
    apply le_add_of_nonneg_of_le (mul_nonneg (by split <;> norm_num) hx)
    exact mul_le_of_le_one_left hx (hf T)
  rw [ite_eq_right hl,add_zero]
  apply mul_le_mul_of_nonneg_right _ hx
  split
  · exact hf T
  rename_i hp
  exact le_of_not_gt fun hv => hp (h T hv (lt_of_not_ge hl))

theorem relative_mass {v w η : ℝ} (hw : 0 ≤ w) (hc : 0 < η)
    {d : ℝ} (hd : 0 ≤ d) (hp : |w-d| < 4*η*d)
    (hl : (1-η)^2*w ≤ v) (hu : v ≤ w) :
    |v-d| < 6*η*d := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hp
  have hn := mul_nonneg (sq_nonneg η) hw
  have hg := mul_nonneg hc.le hd
  by_cases h : d ≤ w
  · have he := mul_le_mul_of_nonneg_left h (sq_nonneg (1-η))
    rw [abs_lt]
    exact ⟨by linarith [mul_nonneg (sq_nonneg η) hd],by linarith⟩
  have he := mul_le_mul_of_nonneg_left (le_of_not_ge h) hc.le
  rw [abs_lt]
  exact ⟨by linarith,by linarith⟩

end AH.Census.Group
