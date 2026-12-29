module

public import Pairing.SplitDecay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Separate the decay paid for the buffer from that used for longer source links -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel

variable {N n m l k L a : ℕ}

theorem divide_with_cap {b y x : ℝ} (hb : 256 ≤ b) (hy : b ≤ y) {r s : ℕ}
    (h : x ≤ reduction y a)
    (hh : x*(b^10)^(r+s) ≤ (2*y^163)^2)
    (hd : n+m ≤ 2*(r+s)+7) :
    x ≤ leak y a * (rate b n * rate b m) := by
  have hb₁ : 1 ≤ b := by linarith
  have hp : 0 < b := by linarith
  have hp' := hp.trans_le hy
  have hl : 0 ≤ leak y a := by unfold leak; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul (rate_lower hb n) (rate_lower hb m) (by positivity) (rate_pos hp _).le) hl)
  rw [div_mul_div_comm,one_mul,← pow_add,← mul_add]
  by_cases hx : x ≤ 0
  · exact hx.trans (by positivity)
  have hpos : 0 < x := lt_of_not_ge hx
  rw [reduction,le_div_iff₀ (by positivity)] at h
  rw [leak,div_mul_div_comm,mul_one,le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  have hm : (b^(2*(n+m)))^2 ≤ (b^10)^(r+s)* (y^14)^2 := by
    rw [← pow_mul,← pow_mul,← pow_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hy _) (by positivity))
    rw [← pow_add]
    exact pow_le_pow_right₀ hb₁ (by omega)
  rw [← mul_assoc x,mul_pow,mul_pow,mul_pow]
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans ?_
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul h hh (by positivity) (sq_nonneg _))
    (sq_nonneg (y^14))
  refine le_trans (le_of_eq ?_) (ht.trans_eq ?_)
  · ring
  ring

theorem rate_weaken {b y : ℝ} (hb : 0 < b) (hy : b ≤ y) (d : ℕ) :
    rate y d ≤ rate b d := by
  rw [rate,rate]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le hy _) (by positivity))

end AH.Sweep.Beacon
