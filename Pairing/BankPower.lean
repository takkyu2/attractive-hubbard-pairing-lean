module

public import Pairing.IslandWall
public import Pairing.SightAccess
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! # Sharing a local decay estimate between the crossed buffer and the observed distance -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wick Wick.Patch GibbsTrace Wire Spectral Records Panel

variable {Y b x z : ℝ} {l m n s : ℕ}

theorem bank_pay (hb : 256 ≤ b) (hy : 1024 ≤ Y) (h : Y ≤ b^16)
    (hn : 0 ≤ x) (hx : x * (b^10)^s ≤ Y^328) (hs : 4090 ≤ s)
    (hd : l+m ≤ s+8) :
    x ≤ 1/Y^1500 * (rate b l * rate b m) := by
  have hp : 0 < b := by linarith
  have hv : 1 ≤ b := by linarith
  have hw : 0 < Y := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul (rate_lower hb l) (rate_lower hb m) (by positivity) (rate_pos hp _).le)
    (by positivity : 0 ≤ 1/Y^1500))
  rw [div_mul_div_comm,one_mul,div_mul_div_comm,one_mul,le_div_iff₀ (by positivity)]
  have h₁ : Y^1828 * (b^(2*l) * b^(2*m)) ≤ (b^10)^s := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le h 1828) (by positivity)).trans ?_
    rw [← pow_add,← pow_mul,← pow_add,← pow_mul]
    exact pow_le_pow_right₀ hv (by omega)
  have h₂ := (mul_le_mul_of_nonneg_left h₁ hn).trans hx
  apply le_of_mul_le_mul_right _ (by positivity : 0 < Y^328)
  rw [one_mul,mul_assoc x,mul_right_comm (Y^1500),← pow_add]
  exact h₂

theorem bank_one (hb : 256 ≤ b) (hy : 1024 ≤ Y) (h : Y ≤ b^16)
    (hn : 0 ≤ x) (hx : x * (b^10)^s ≤ 2*Y^163) (hs : 4090 ≤ s)
    (hd : l ≤ s+8) :
    x ≤ 1/Y^1500 * rate b l := by
  have hw : 1 ≤ Y := by linarith
  have hv : 2*Y^163 ≤ Y^328 := by
    rw [show 328 = 163+165 by decide,pow_add,mul_comm]
    exact mul_le_mul_of_nonneg_left ((show 2 ≤ Y by linarith).trans
      (le_self_pow₀ hw (by decide : 165 ≠ 0))) (by positivity)
  simpa [rate] using bank_pay (m := 0) hb hy h hn (hx.trans hv) hs (by simpa using hd : l+0 ≤ s+8)

theorem bank_two (hb : 256 ≤ b) (hy : 1024 ≤ Y) (h : Y ≤ b^16)
    (hn : 0 ≤ x) (hz : 0 ≤ z) (hx : x * (b^10)^n ≤ 2*Y^163)
    (hv : z * (b^10)^s ≤ 2*Y^163) (hs : 4090 ≤ n+s) (hd : l+m ≤ n+s+8) :
    x*z ≤ 1/Y^1500 * (rate b l * rate b m) := by
  apply bank_pay hb hy h (mul_nonneg hn hz) _ hs hd
  have hw : 1 ≤ Y := by linarith
  rw [pow_add,mul_mul_mul_comm]
  apply (mul_le_mul hx hv (by positivity) (by positivity)).trans
  rw [mul_mul_mul_comm,← pow_add,show 328 = 2 + (163+163) by decide,pow_add Y 2]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [hy]) (by positivity)

end AH.Sweep.Beacon
