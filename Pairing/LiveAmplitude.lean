module

public import Pairing.FractionPins
public import Pairing.ActiveWindow
public import Pairing.WindowLaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Recovering the true sweep amplitude uniformly on all candidate windows -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records

variable {n : ℕ} {X J : Type} (T : Record X (side n)) (b : Bin n) (R : Tape n J)
  (j k : J) (t β : ℝ)

def liveAmplitude (i : ℕ) := dt (side n)*β*t*(active T (stages b R j k i)).card
def liveMass (h : ℕ) := ∑ i ∈ choices b R j k h, liveAmplitude T b R j k t β i ^ 2

variable {T b R j k t β} {L h i : ℕ} {U η y : ℝ}

theorem lost_small (hg : GapScales (dt (side n)*(β*U/2)) y L h)
    (hl : Sweep.lost T*(β*U/2) ≤ η/y) (hη : 0 < η)
    (hi : i ∈ choices b R j k h) :
    ((Sweep.occupiedSteps T).card:ℝ) ≤ η * lengthAt b R j k i := by
  apply le_of_mul_le_mul_left _ hg.pos
  have hh : ((h+1:ℕ):ℝ) ≤ lengthAt b R j k i := by exact_mod_cast choice_length hi
  have hv := hg.wait.trans (mul_le_mul_of_nonneg_right hh hg.pos.le)
  have he := mul_le_mul_of_nonneg_left hv hη.le
  rw [← mul_div_assoc,mul_one] at he
  unfold Sweep.lost at hl
  linarith only [hl,he]

theorem sweep_amplitude (ht : 0 < t) (hβ : 0 < β)
    (hg : GapScales (dt (side n)*(β*U/2)) y L h)
    (hl : Sweep.lost T*(β*U/2) ≤ η/y) (hη : 0 < η)
    (hi : i ∈ choices b R j k h) :
    (1-η)*amplitude b R j k t β i ≤ liveAmplitude T b R j k t β i ∧
    liveAmplitude T b R j k t β i ≤ amplitude b R j k t β i := by
  have hh := active_lower T (stages b R j k i)
  have hu := active_le T (stages b R j k i)
  rw [stages_card _ _ _ _ _ (mem_range.mp (mem_filter.mp hi).1)] at hh hu
  have hw : (lengthAt b R j k i:ℝ) ≤ (active T (stages b R j k i)).card +
      ((Sweep.occupiedSteps T).card:ℝ) := by exact_mod_cast hh
  have hd : 0 < dt (side n)*β*t := by unfold dt; positivity
  unfold amplitude liveAmplitude
  rw [mul_left_comm (1-η)]
  exact ⟨mul_le_mul_of_nonneg_left (by linarith only [lost_small hg hl hη hi,hw]) hd.le,
    mul_le_mul_of_nonneg_left (by exact_mod_cast hu) hd.le⟩

theorem sweep_mass (ht : 0 < t) (hβ : 0 < β)
    (hg : GapScales (dt (side n)*(β*U/2)) y L h)
    (hl : Sweep.lost T*(β*U/2) ≤ η/y) (hη : 0 < η) (hc : η ≤ 1)
    (b : Bin n) (R : Tape n J) (j k : J) :
    (1-η)^2*jumpMass b R j k h t β ≤ liveMass T b R j k t β h ∧
    liveMass T b R j k t β h ≤ jumpMass b R j k h t β := by
  rw [jumpMass,liveMass,Finset.mul_sum]
  constructor <;> apply sum_le_sum <;> intro i hi
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hc)
      (amplitude_pos _ _ _ _ _ ht hβ hi).le) (sweep_amplitude ht hβ hg hl hη hi).1 _
  exact pow_le_pow_left₀ (by unfold liveAmplitude dt; positivity)
    (sweep_amplitude ht hβ hg hl hη hi).2 _

end AH.Census.Group
