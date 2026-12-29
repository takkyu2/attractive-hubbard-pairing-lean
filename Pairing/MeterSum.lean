module

public import Pairing.Meter
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Comparing the measured durations with exchange time and isolating bin ends -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records

variable {n : ℕ} {X J C : Type} {T : Record X (side n)} {b : Bin n}
  {F : J → C} {c : C} {R : Tape n J} {j k : J} {h L : ℕ} {t U β η : ℝ}

theorem live_up (ht : 0 < t) (hβ : 0 < β) :
    liveMass T b R j k t β h ≤ jumpMass b R j k h t β := by
  unfold liveMass jumpMass
  apply sum_le_sum
  intro i hi
  have hh := active_le T (stages b R j k i)
  rw [stages_card _ _ _ _ _ (mem_range.mp (mem_filter.mp hi).1)] at hh
  unfold liveAmplitude amplitude dt
  gcongr

theorem meter_up (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β)
    (hf : frequent F c b R L) (hj : F j = c) (hk : F k = c)
    (hr : |dt (side n)*(β*U/2)*Renewal.power (hits b R j k) - b.len| < 3*η*b.len)
    (T : Record X (side n)) (h : ℕ) :
    (dt (side n)*β*t)^2 * ∑ v ∈ b.indices, meter T b R j k h v ≤
      (1+3*η)*duration b.indices (β*scale t U) := by
  rw [meter_total]
  apply le_trans (live_up ht hβ)
  rw [mass_exact _ _ _ _ _ ht hU,duration,b.size]
  have hx : 0 ≤ dt (side n)*(β*U/2) := by unfold dt; positivity
  have hd : 0 ≤ dt (side n)*(β*scale t U) := by unfold scale dt; positivity
  have hm := mul_le_mul_of_nonneg_left (trim hf hj hk h).1 hx
  have ha := (abs_lt.mp hr).2
  have hh : dt (side n)*(β*U/2)*squared b R j k h ≤ (1+3*η)*b.len := by
    linarith only [hm,ha]
  exact (mul_le_mul_of_nonneg_left hh hd).trans_eq (by ring)

theorem outside_sum {α : Type} (S D : Finset α) {f g : α → ℝ}
    {M : ℝ} (hm : 0 ≤ M) (hf : ∀ i, f i ≤ M) (hg : ∀ i, 0 ≤ g i)
    (hh : ∀ i ∈ S, i ∉ D → f i ≤ g i) :
    ∑ i ∈ S, f i ≤ ∑ i ∈ S, g i + D.card * M := by
  have h₁ : ∑ i ∈ S, f i ≤ ∑ i ∈ S, (g i + if i ∈ D then M else 0) := by
    apply sum_le_sum
    intro i hi
    split
    · exact (hf i).trans (le_add_of_nonneg_left (hg i))
    rename_i hn
    rw [add_zero]
    exact hh i hi hn
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at h₁
  exact h₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (card_le_card fun i hi => (mem_filter.mp hi).2)) hm))

end AH.Census.Group
