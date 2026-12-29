module

public import Pairing.RunEnds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cost of deleting short gaps and gaps meeting the ends of a bin -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Renewal

variable {m W h : ℕ} {H : ℕ → Prop} {g : ℕ → ℕ} (A : ℕ → Prop)

def taken (H : ℕ → Prop) (g : ℕ → ℕ) (i : ℕ) : ℝ := if A i then segment H g i ^ 2 else 0

def keep (H : ℕ → Prop) (g : ℕ → ℕ) (m W h : ℕ) :=
  ∀ i < m, H i → W ≤ i+1 → i+1+W ≤ m → h+1 ≤ g (i+1) → A i

variable {A}

theorem local_loss (hw : ∀ i ≤ m, g i ≤ W)
    (ha : keep A H g m W h) {i : ℕ} (hi : i < m) :
    segment H g i ^ 2 - taken A H g i ≤
      W*(firstStrip W (segment H g) i + lastStrip m W (segment H g) i) + h*segment H g i := by
  have hp := segment_nn H g i
  have h₁ : 0 ≤ firstStrip W (segment H g) i := by unfold firstStrip; split <;> first | assumption | simp
  have h₂ : 0 ≤ lastStrip m W (segment H g) i := by unfold lastStrip; split <;> first | assumption | simp
  have h₃ : segment H g i ≤ W := by
    rw [segment]
    split
    · exact_mod_cast hw _ hi
    exact Nat.cast_nonneg _
  have h₄ : segment H g i ^ 2 ≤ W * segment H g i := by
    rw [sq]; exact mul_le_mul_of_nonneg_right h₃ hp
  unfold taken
  split
  · rw [sub_self]; positivity
  rename_i hn
  rw [sub_zero]
  by_cases hl : i < W
  · rw [firstStrip,ite_eq_left hl]
    exact h₄.trans ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h₂)
      (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right (by positivity)))
  by_cases hr : m ≤ i+W
  · rw [lastStrip,ite_eq_left hr]
    exact h₄.trans ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h₁)
      (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right (by positivity)))
  have hv : segment H g i ≤ h := by
    rw [segment]
    split
    · rename_i hh
      have hx : g (i+1) ≤ h := le_of_not_gt fun he =>
        hn (ha i hi hh (by omega) (by omega) he)
      exact_mod_cast hx
    exact Nat.cast_nonneg _
  rw [sq]
  exact (mul_le_mul_of_nonneg_right hv hp).trans (le_add_of_nonneg_left (by positivity))

def includedMass (A : ℕ → Prop) (H : ℕ → Prop) (g : ℕ → ℕ) (m : ℕ) :=
  ∑ i ∈ range m, taken A H g i

theorem discard (he : g m = 0) (hg : follows H g m)
    (hw : ∀ i ≤ m, g i ≤ W) (ha : keep A H g m W h) :
    includedMass A H g m ≤ power (clock H m) ∧
      power (clock H m) - includedMass A H g m ≤ 4*(W:ℝ)^2+h*m := by
  rw [(indexed H g he hg).2,includedMass]
  constructor
  · apply le_add_of_nonneg_of_le (sq_nonneg _)
    exact sum_le_sum fun i _ => by unfold taken; split <;> simp [sq_nonneg]
  have hh := sum_le_sum (s := range m) fun i hi => local_loss hw ha (mem_range.mp hi)
  simp only [sum_sub_distrib,sum_add_distrib,← Finset.mul_sum] at hh
  obtain ⟨h₁,h₂,h₃⟩ := strip_budgets he hg hw
  have h₄ : (g 0:ℝ) ≤ W := by exact_mod_cast hw _ (Nat.zero_le _)
  have h₅ := pow_le_pow_left₀ (Nat.cast_nonneg _) h₄ 2
  linarith only [hh,h₅,mul_le_mul_of_nonneg_left (add_le_add h₂ h₃) (Nat.cast_nonneg W),
    mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg h)]

end AH.Renewal
