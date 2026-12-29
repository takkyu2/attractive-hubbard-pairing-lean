module

public import Pairing.TrialUnion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Renewal deviations with the exact finite mesh correction -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group
open Records

variable {x η m : ℝ} {l : ℕ}

theorem correction (hx : 0 < x) (hm : 2 ≤ m) (hc : x*m ≤ η) (hη : η ≤ 1) :
    x/2 ≤ corrected m x ∧ 2*corrected m x ≤ η := by
  have hn := mul_nonneg hx.le (sub_nonneg.mpr hm)
  have hd : 0 < 1+x*(m-2) := by linarith
  exact ⟨div_le_div_of_nonneg_left hx.le hd (by linarith),
    (mul_le_mul_of_nonneg_left (div_le_self hx.le (by linarith : 1 ≤ 1+x*(m-2)))
      (by norm_num : (0:ℝ) ≤ 2)).trans ((mul_comm ..).le.trans
        ((mul_le_mul_of_nonneg_left hm hx.le).trans hc))⟩

theorem correction_loss (hx : 0 < x) (hm : 2 ≤ m) (hc : x*m ≤ η) (hη : η ≤ 1)
    (Y : Renewal.Bits l) (h : 3*η*l ≤ |x*Renewal.power Y - l|) :
    η*l ≤ |corrected m x * Renewal.power Y - l| := by
  have hn := mul_nonneg hx.le (sub_nonneg.mpr hm)
  have hd : 0 < 1+x*(m-2) := by linarith
  have he : x*Renewal.power Y - l =
      (1+x*(m-2))*(corrected m x*Renewal.power Y - l)+x*(m-2)*l := by
    unfold corrected
    field_simp
    ring
  rw [he] at h
  have hh := h.trans (abs_add_le ..)
  rw [abs_mul,abs_of_pos hd,abs_of_nonneg (mul_nonneg hn (Nat.cast_nonneg _))] at hh
  have hh' := mul_le_mul_of_nonneg_right (show 1+x*(m-2) ≤ 2 by linarith)
    (abs_nonneg (corrected m x*Renewal.power Y - l))
  linarith only [hh,hh',mul_le_mul_of_nonneg_right (show x*(m-2) ≤ η by linarith)
    (Nat.cast_nonneg l)]

variable {n : ℕ} {J C : Type} [Fintype J] (b : Bin n) {F : J → C} {c : C} {j k : J}
  {S : Finset (Coord n)} (z : State J n)

def offRate (j k : J) (x η : ℝ) (R : Tape n J) :=
  3*η*b.len ≤ |x*Renewal.power (hits b R j k) - b.len|

theorem trial_tail (hs : b.indices ⊆ S) (hj : F j = c) (hk : F k = c) (hne : j ≠ k)
    (hx : 0 < x) (hc : x*(sites F c).card ≤ η) (hη : η ≤ 1) (hl : 2 ≤ x*b.len) :
    chance (trialLaw F c S z x) (offRate b j k x η) ≤ 384/(x*b.len*η^2) := by
  have hm := dim_lower hj hk hne
  obtain ⟨he,hp⟩ := correction hx hm hc hη
  let a := corrected (sites F c).card x
  have ha : 0 < a := (half_pos hx).trans_le he
  have hη' : 0 < η := (mul_pos (by norm_num) ha).trans_le hp
  have hl' : 1 ≤ a*b.len := by
    change x/2 ≤ a at he
    linarith only [hl,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg b.len)]
  have hb := Renewal.tail_bound ha (hp.trans hη) hp hl'
  rw [← union_law b hj hk hx hne z hs] at hb
  apply le_trans _ (hb.trans ?_)
  · unfold chance
    apply sum_le_sum
    intro R _
    have hv := trial_nn F c S z hx.le R
    rw [Renewal.missed]
    split
    · rename_i h
      rw [ite_eq_left (correction_loss hx hm hc hη _ h),one_mul]
    split <;> simp [hv]
  have h₁ : 0 < x*b.len := by linarith
  rw [div_le_div_iff₀ (mul_pos (zero_lt_one.trans_le hl') (by positivity)) (mul_pos h₁ (by positivity))]
  change x/2 ≤ a at he
  linarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (b.len:ℝ)*η^2)]

end AH.Census.Group
