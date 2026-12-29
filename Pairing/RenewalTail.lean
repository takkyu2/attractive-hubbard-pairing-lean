module

public import Pairing.RenewalMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # A quantitative two-clock law of large numbers on a finite bin -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Renewal

variable {m : ℕ} {a ε : ℝ}

def hit (a : ℝ) := 2*a/(1+2*a)

def missed (a ε : ℝ) (x : Bits m) :=
  if ε*m ≤ |a*power x - m| then (1:ℝ) else 0

theorem hit_le (ha : 0 ≤ a) : hit a ≤ 1 :=
  (div_le_one (by positivity : 0 < 1+2*a)).mpr (by linarith)

theorem miss_deviation (ha : 0 < a) (he : 2*a ≤ 1) (ht : 2*a ≤ ε) (x : Bits m) :
    (a*m*ε/2)^2 * missed a ε x ≤
      ((hit a)^2*power x - m*(hit a)*(2-hit a))^2 := by
  unfold missed
  split
  · rename_i h
    rw [mul_one,← sq_abs ((hit a)^2*power x - _)]
    have ht' : 0 < ε := by linarith
    apply pow_le_pow_left₀ (by positivity)
    have hx : hit a ^ 2*power x - m*hit a*(2-hit a) =
        ((hit a)^2/a) * (a*power x - m - a*m) := by
      unfold hit; field_simp; ring
    have hp : a ≤ hit a := (le_div_iff₀ (by positivity : 0 < 1+2*a)).mpr
      (by nlinarith only [mul_le_mul_of_nonneg_left he ha.le])
    have hp' : a ≤ (hit a)^2/a := (le_div_iff₀ ha).mpr (by nlinarith)
    rw [hx,abs_mul,abs_of_nonneg (ha.le.trans hp')]
    have hr : (m:ℝ)*ε/2 ≤ |a*power x - m - a*m| := by
      have hv := abs_sub_abs_le_abs_sub (a*power x - m) (a*m)
      rw [abs_of_nonneg (by positivity : 0 ≤ a*m)] at hv
      linarith only [hv,h,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg m)]
    exact le_trans (le_of_eq (by ring : a*m*ε/2 = a*(m*ε/2)))
      (mul_le_mul hp' hr (by positivity) (by positivity))
  rw [mul_zero]
  exact sq_nonneg _

theorem tail_bound (ha : 0 < a) (he : 2*a ≤ 1) (ht : 2*a ≤ ε) (hm : 1 ≤ a*m) :
    E (hit a) (missed (m := m) a ε) ≤ 192/(a*m*ε^2) := by
  have hp : 0 < hit a := by unfold hit; positivity
  have hb := (E_mono (hit a) hp.le (hit_le ha.le) (miss_deviation (m := m) ha he ht)).trans
    (deviation hp.le (hit_le ha.le) m)
  rw [E_mul] at hb
  have hv : hit a ≤ 2*a := div_le_self (by positivity) (by linarith)
  have hr : 0 < a*m := zero_lt_one.trans_le hm
  have hε : 0 < ε := by linarith
  have hd : 0 < a*m*ε^2 := mul_pos hr (by positivity)
  rw [le_div_iff₀ hd]
  apply le_of_mul_le_mul_left _ hr
  linarith only [hb,hm,mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg m)]

end AH.Renewal
