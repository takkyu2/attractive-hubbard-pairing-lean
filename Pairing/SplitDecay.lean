module

public import Pairing.Trigger
public import Pairing.DeepEdge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Splitting decay between the buffer and the distances from the cutoff -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel

variable {N n m l k L a : ℕ}

def leak (b : ℝ) (a : ℕ) := (2*b^163)^2 * b^14 / (b^5)^(a+1)

theorem divide_decay {b x : ℝ} (hb : 256 ≤ b) {r s : ℕ}
    (h : x ≤ reduction b a)
    (hh : x*(b^10)^(r+s) ≤ (2*b^163)^2)
    (hd : n+m ≤ 2*(r+s)+7) :
    x ≤ leak b a * (rate b n * rate b m) := by
  have hb₁ : 1 ≤ b := by linarith
  have hp : 0 < b := by linarith
  have hl : 0 ≤ leak b a := by unfold leak; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul (rate_lower hb n) (rate_lower hb m) (by positivity) (rate_pos hp _).le) hl)
  rw [div_mul_div_comm,one_mul,← pow_add,← mul_add]
  by_cases hx : x ≤ 0
  · exact hx.trans (by positivity)
  have hpos : 0 < x := lt_of_not_ge hx
  rw [reduction,le_div_iff₀ (by positivity)] at h
  have he := mul_le_mul h hh (by positivity) (sq_nonneg _)
  rw [← pow_mul,← pow_mul] at he
  rw [leak,div_mul_div_comm,mul_one,le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  have hm : b^((5*(a+1)+2*(n+m))*2) ≤ b^(5*2*(a+1)+10*(r+s))*b^28 := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hb₁ (by omega)
  rw [mul_pow,← pow_mul,← pow_add,← pow_mul]
  apply (mul_le_mul_of_nonneg_left hm (sq_nonneg x)).trans
  rw [← mul_assoc]
  have he' : x^2 * b^(5*2*(a+1)+10*(r+s)) ≤ (2*b^163)^2 * (2*b^163)^2 := by
    rw [show 5*2 = 10 by decide,pow_add]
    convert he using 1
    ring
  apply (mul_le_mul_of_nonneg_right he' (by positivity : 0 ≤ b^28)).trans
  exact le_of_eq (by ring)

end AH.Sweep.Beacon
