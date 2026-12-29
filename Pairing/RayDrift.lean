module

public import Pairing.RaySlots
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bounded speed at all resolutions -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic.RayPath
open QXY QXY.Ray Function


variable {Ω : Type} {μ : Mean Ω} {m s t w i j b n : ℕ} {a c : ℝ}
  {f : ℕ → Ω → ℝ}

variable {o o' : Sample w} {d : Bool} {x x' : Color i} {r : ℕ}

def speed (o : Sample w) (d : Bool) (j r : ℕ) :=
  (digit o j (r/16^j) d:ℝ) / 16^j

def drift (o : Sample w) (d : Bool) (t : ℕ) :=
  ∑ r ∈ range t, ∑ j ∈ range (w+1), speed o d j r

theorem speed_interval (o : Sample w) (d : Bool) (j r : ℕ) :
    0 ≤ speed o d j r ∧ speed o d j r ≤ (1/2:ℝ)^j := by
  unfold speed
  have he : (digit o j (r/16^j) d:ℝ) ≤ 8^j := by exact_mod_cast (digit_lt o j _ d).le
  refine ⟨by positivity, (div_le_div_of_nonneg_right he (by positivity)).trans_eq ?_⟩
  rw [← div_pow]
  norm_num

@[simp] theorem drift_origin (o : Sample w) (d : Bool) : drift o d 0 = 0 := by simp [drift]

theorem drift_step (o : Sample w) (d : Bool) (r : ℕ) :
    |drift o d (r+1) - drift o d r| ≤ 2 := by
  unfold drift
  rw [sum_range_succ,add_sub_cancel_left,abs_of_nonneg
    (sum_nonneg (fun j _ => (speed_interval o d j r).1))]
  exact (sum_le_sum fun j _ => (speed_interval o d j r).2).trans (half_sum _)

theorem drift_lip (o : Sample w) (d : Bool) (s t : ℕ) (hs : s ≤ t) :
    |drift o d t - drift o d s| ≤ 2*((t:ℝ) - s) := by
  induction t, hs using Nat.le_induction with
  | base => simp
  | succ t _ ih =>
    rw [Nat.cast_succ]
    linarith [drift_step o d t,abs_sub_le (drift o d (t+1)) (drift o d t) (drift o d s)]

namespace Block

variable (h : Block w i b s t) (o : Sample w) (x : Color i) (d : Bool)

theorem grid (i b r : ℕ) : r/16^i = b ↔ r ∈ Ico (b*16^i) ((b+1)*16^i) := by
  have hp : 0 < 16^i := by positivity
  rw [mem_Ico,← Nat.le_div_iff_mul_le hp,← Nat.div_lt_iff_lt_mul hp]
  omega

theorem outside (hr : r ∉ Ico (b*16^i) ((b+1)*16^i)) (j : ℕ) :
    speed (h.write o x) d j r = speed o d j r := by
  unfold speed
  rw [h.other o x d (show j ≠ i ∨ r/16^j ≠ b by
    by_cases hji : j = i
    · subst j; exact Or.inr (mt (grid ..).mp hr)
    exact Or.inl hji)]

theorem past (hr : r ≤ s) :
    drift (h.write o x) d r = drift o d r := by
  refine sum_congr rfl fun z hz => sum_congr rfl fun j _ => h.outside o x d ?_ j
  exact fun he => (mem_range.mp hz).not_ge (hr.trans (h.start.trans (mem_Ico.mp he).1))

end Block
end AH.Cubic.RayPath
