module

public import Pairing.ExactOverlap
public import Pairing.PanelBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Absolute size of every chosen moving tile on a prepared clock -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records

variable {N n : ℕ} {t U β y η : ℝ} {L h : ℕ}

theorem scale_tick (ht : 0 < t) (hy : y^100 = U/t) :
    y^100 * (dt N * β * t) = 2 * (dt N * (β*U/2)) := by
  rw [hy]
  field_simp

theorem used_tick (ht : 0 < t) (hy : y^100 = U/t)
    (hg : GapScales (dt N*(β*U/2)) y L h) :
    (L:ℝ) * (dt N * β * t) ≤ 6/y^99 := by
  have hp := zero_lt_one.trans_le hg.wide
  apply le_of_mul_le_mul_left _ (show 0 < y^100 by positivity)
  rw [mul_left_comm,scale_tick ht hy,show y^100 * (6/y^99) = 6*y by field_simp]
  linarith only [hg.hi]

variable {X J C : Type} {b : Bin n} {R : Tape n J} {T : Record X (side n)}
  {j k : J} {F : J → C} {c : C} {i : ℕ}

theorem size_bounds (ht : 0 < t) (hβ : 0 < β) (hy : y^100 = U/t)
    (hg : GapScales (dt (side n)*(β*U/2)) y L h)
    (hl : Sweep.lost T*(β*U/2) ≤ η/y) (hη : 0 < η) (he : η ≤ 1/2)
    (hf : frequent F c b R L) (hj : F j = c)
    (hi : i ∈ choices b R j k h) :
    1 ≤ (y^51)^2 * liveAmplitude T b R j k t β i ∧
    liveAmplitude T b R j k t β i ≤ 12/y^99 := by
  have hp := zero_lt_one.trans_le hg.wide
  have hx : 0 ≤ dt (side n) * β * t := by unfold dt; positivity
  obtain ⟨ha,hb⟩ := sweep_amplitude ht hβ hg hl hη hi
  constructor
  · have hh : (1:ℝ)/y ≤ (lengthAt b R j k i:ℝ) * (dt (side n)*(β*U/2)) :=
      hg.wait.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast choice_length hi) hg.pos.le)
    have hc : (1:ℝ)/2 * amplitude b R j k t β i ≤ liveAmplitude T b R j k t β i :=
      (mul_le_mul_of_nonneg_right (by linarith only [he]) (amplitude_pos _ _ _ _ _ ht hβ hi).le).trans ha
    refine le_trans hg.wide (le_trans ?_ (mul_le_mul_of_nonneg_left hc (sq_nonneg _)))
    rw [amplitude,← pow_mul,show 51*2=100+2 by decide,pow_add]
    rw [show y^100*y^2*(1/2*(dt (side n)*β*t*(lengthAt b R j k i:ℝ))) =
        y^2*((lengthAt b R j k i:ℝ)*(y^100*(dt (side n)*β*t)) / 2) by ring,scale_tick ht hy]
    apply le_trans (le_of_eq (show y = y^2*(1/y) by field_simp))
    exact mul_le_mul_of_nonneg_left (by linarith only [hh]) (sq_nonneg _)
  have hu : (lengthAt b R j k i:ℝ) ≤ 2*L := by exact_mod_cast union_span hf hj k (i+1)
  rw [amplitude] at hb
  apply hb.trans
  apply le_trans (mul_le_mul_of_nonneg_left hu hx)
  rw [show 12/y^99 = 2*(6/y^99) by ring,mul_left_comm,mul_comm (dt (side n)*β*t)]
  exact mul_le_mul_of_nonneg_left (used_tick ht hy hg) (by norm_num)

end AH.Census.Group
