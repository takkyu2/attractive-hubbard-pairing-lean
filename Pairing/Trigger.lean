module

public import Pairing.GridEnvelope
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Exponential threshold with a summable correction -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Sweep.Beacon

def rate (b : ℝ) (l : ℕ) := 1 / (b^l * ((l:ℝ)+1)^8)
def budget (b : ℝ) (l : ℕ) := b^40 * rate b l

variable {b : ℝ} {l m : ℕ}

theorem rate_pos (hb : 0 < b) (l : ℕ) : 0 < rate b l := by unfold rate; positivity
theorem budget_pos (hb : 0 < b) (l : ℕ) : 0 < budget b l :=
  mul_pos (by positivity) (rate_pos hb l)

theorem rate_upper (hb : 0 < b) (l : ℕ) : rate b l ≤ 1 / b^l := by
  unfold rate
  exact one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (by simp)))

theorem nat_pow (l : ℕ) : (l:ℝ)+1 ≤ 2^l := by
  induction l with
  | zero => norm_num
  | succ l ih =>
    rw [Nat.cast_succ,pow_succ]
    linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := l)]

theorem rate_lower (hb : 256 ≤ b) (l : ℕ) : 1 / b^(2*l) ≤ rate b l := by
  have hb' : 0 < b := by linarith
  unfold rate
  apply one_div_le_one_div_of_le (by positivity)
  rw [two_mul,pow_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply (pow_le_pow_left₀ (by positivity) (nat_pow l) 8).trans
  rw [← pow_mul,mul_comm, pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by norm_num; exact hb) _

theorem separated (hb : 256 ≤ b) (hm : 4*l+4 ≤ m) :
    rate b m ≤ rate b l / b * (1/2:ℝ)^m := by
  have hp : 1 ≤ b := by linarith
  have hpos := zero_lt_one.trans_le hp
  apply (rate_upper hpos m).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (rate_lower hb l) hpos.le) (by positivity))
  rw [div_pow,one_pow,div_div,div_mul_div_comm,one_mul]
  apply one_div_le_one_div_of_le (by positivity)
  suffices b^(2*l) * b * 2^m ≤ b^m from this
  apply le_of_sq_le_sq _ (by positivity)
  rw [← pow_succ,mul_pow,← pow_mul,← pow_mul,mul_comm m, pow_mul 2 2 m,
    ← pow_mul b m 2]
  calc
    _ ≤ b^((2*l+1)*2) * b^m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by norm_num; linarith) m)
        (by positivity)
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ hp (by omega)

end AH.Sweep.Beacon
