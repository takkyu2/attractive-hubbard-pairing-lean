module

public import Pairing.RayPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integer rounding of a tilted path with reflected noise -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic.RayPath
open QXY QXY.Ray Function


variable {Ω : Type} {μ : Mean Ω} {m s t w i j b n : ℕ} {a c : ℝ}
  {f : ℕ → Ω → ℝ}

variable {o o' : Sample w} {d : Bool} {x x' : Color i} {r : ℕ}

variable {v : Bool → ℤ}

def run (v : Bool → ℤ) (o : Sample w) (d : Bool) (t : ℕ) :=
  (v d : ℝ) / w * t + drift o d (fold w t)

def line (v : Bool → ℤ) (o : Sample w) (d : Bool) (t : ℕ) := ⌊run v o d t⌋

@[simp] theorem line_first (v : Bool → ℤ) (o : Sample w) (d : Bool) :
    line v o d 0 = 0 := by simp [line,run,fold]

theorem line_last (hv : (v d).natAbs ≤ w) (o : Sample w) :
    line v o d w = v d := by
  by_cases h : w = 0
  · exact (congrArg (line v o d) h).trans ((line_first v o d).trans (by omega))
  simp [line,run,fold,div_mul_cancel₀ _ (show (w:ℝ) ≠ 0 by positivity)]

theorem tilt_le (hv : (v d).natAbs ≤ w) :
    |(v d:ℝ) / w| ≤ 1 := by
  by_cases h : w = 0
  · simp [h]
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg w (α := ℝ)),div_le_iff₀ (by positivity),one_mul,abs_le]
  constructor
  · exact_mod_cast (show -(w:ℤ) ≤ v d by omega)
  exact_mod_cast (show v d ≤ (w:ℤ) by omega)

theorem drift_change (o : Sample w) (d : Bool) (hs : s ≤ t+r) (ht : t ≤ s+r) :
    |drift o d s - drift o d t| ≤ 2*r := by
  rcases le_total s t with h|h
  · rw [abs_sub_comm]
    have ha : (t:ℝ) ≤ s+r := by exact_mod_cast ht
    linarith [drift_lip o d s t h]
  have ha : (s:ℝ) ≤ t+r := by exact_mod_cast hs
  linarith [drift_lip o d t s h]

theorem line_change (hv : (v d).natAbs ≤ w) (o : Sample w) (hs : s ≤ t+r) (ht : t ≤ s+r) :
    (line v o d s - line v o d t).natAbs ≤ 3*r := by
  have hd := drift_change (s := fold w s) (t := fold w t) (r := r) o d
    (by unfold fold; omega) (by unfold fold; omega)
  have hs' : (s:ℝ) ≤ t+r := by exact_mod_cast hs
  have ht' : (t:ℝ) ≤ s+r := by exact_mod_cast ht
  have he : |(v d:ℝ) / w * ((s:ℝ)-t)| ≤ r := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (tilt_le hv)).trans
      (abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩)
  rw [mul_sub] at he
  have hh : |run v o d s - run v o d t| ≤ ((3*r:ℕ):ℝ) := by
    rw [abs_sub_le_iff] at hd he ⊢
    unfold run; push_cast
    constructor <;> linarith
  rw [abs_sub_le_iff] at hh
  have ha := Int.floor_mono (sub_le_iff_le_add'.mp hh.1)
  have hb := Int.floor_mono (sub_le_iff_le_add'.mp hh.2)
  rw [Int.floor_add_natCast] at ha hb
  unfold line
  omega

end AH.Cubic.RayPath
