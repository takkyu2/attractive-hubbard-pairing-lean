module

public import Pairing.RunIndex
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Deterministic total-length budgets on the two boundary strips -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Renewal

variable {m W : ℕ} {H : ℕ → Prop} {g : ℕ → ℕ}

def firstStrip (W : ℕ) (a : ℕ → ℝ) (i : ℕ) : ℝ := if i < W then a i else 0
def lastStrip (m W : ℕ) (a : ℕ → ℝ) (i : ℕ) : ℝ := if m ≤ i+W then a i else 0

theorem first_strip (m W : ℕ) (a : ℕ → ℝ) :
    ∑ i ∈ range m, firstStrip W a i = ∑ i ∈ range (min m W), a i := by
  unfold firstStrip
  rw [← sum_filter]
  refine sum_congr ?_ (fun i _ => rfl)
  ext i
  simp [lt_min_iff]

theorem last_strip (m W : ℕ) (a : ℕ → ℝ) :
    ∑ i ∈ range m, lastStrip m W a i =
      (∑ i ∈ range m, a i) - ∑ i ∈ range (m-W), a i := by
  rw [eq_sub_iff_add_eq,← show min m (m-W) = m-W from min_eq_right (Nat.sub_le ..),
    ← first_strip,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by
    unfold firstStrip lastStrip
    split_ifs <;> first | ring1 | omega

theorem strip_budgets (he : g m = 0) (hg : follows H g m)
    (hw : ∀ i ≤ m, g i ≤ W) :
    (∑ i ∈ range m, segment H g i) ≤ m ∧
    (∑ i ∈ range m, firstStrip W (segment H g) i) ≤ 2*W ∧
    (∑ i ∈ range m, lastStrip m W (segment H g) i) ≤ W := by
  rw [first_strip,last_strip,length_prefix H g hg le_rfl,length_prefix H g hg (min_le_left ..),
    length_prefix H g hg (Nat.sub_le ..),he,Nat.cast_zero]
  have hm : ((min m W:ℕ):ℝ) ≤ W := by exact_mod_cast min_le_right m W
  have h₁ : (g (min m W):ℝ) ≤ W := by exact_mod_cast hw _ (min_le_left ..)
  have h₂ : (m:ℝ) ≤ ((m-W:ℕ):ℝ)+W := by exact_mod_cast (by omega : m ≤ m-W+W)
  exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) (g 0)],
    by linarith [Nat.cast_nonneg (α := ℝ) (g 0)],
    by linarith [Nat.cast_nonneg (α := ℝ) (g (m-W))]⟩

end AH.Renewal
