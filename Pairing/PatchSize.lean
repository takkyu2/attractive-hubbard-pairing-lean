module

public import Pairing.SectorWidth
public import Pairing.Density
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! # Scale of the auxiliary square for spatial averages -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Block

def index (K ν : ℝ) := cell K ν ^ 4
def width0 (K ν : ℝ) := side (index K ν)

theorem width0_ge (K ν : ℝ) : 4 ≤ (width0 K ν:ℝ) := by
  unfold width0 side
  push_cast
  linarith only [Nat.cast_nonneg (α := ℝ) (index K ν)]

variable {ν K : ℝ} (hv : 0 < ν) (hv' : ν ≤ 1) (hk : 4 ≤ K)
include hv hv' hk

omit hv' in
theorem cell_scale : 1 ≤ ν * (cell K ν:ℝ)^2 := by
  have hp := Real.sqrt_pos.mpr hv
  have h := (div_le_iff₀ hp).mp (Nat.le_ceil (K / Real.sqrt ν))
  have e : (1:ℝ) ≤ (cell K ν:ℝ) * Real.sqrt ν := by unfold cell; linarith only [h,hk]
  have h' := pow_le_pow_left₀ zero_le_one e 2
  rwa [mul_pow,Real.sq_sqrt hv.le,one_pow,mul_comm] at h'

theorem cell_width : (cell K ν:ℝ) ≤ width0 K ν := by
  unfold width0 side index
  push_cast
  have he : 1 ≤ (cell K ν:ℝ) := by linarith only [cell_four hk hv hv']
  exact (le_self_pow₀ he (by norm_num : 4 ≠ 0)).trans (le_add_of_nonneg_right (by norm_num))

omit hv' in
theorem width_scale : 1 ≤ ν^2 * (width0 K ν:ℝ) := by
  have h := pow_le_pow_left₀ zero_le_one (cell_scale hv hk) 2
  rw [one_pow,mul_pow,← pow_mul,show (2:ℕ)*2 = 4 by rfl] at h
  unfold width0 side index
  push_cast
  linarith only [h,sq_nonneg ν]

theorem width_thermal : Real.sqrt (1/ν) ≤ width0 K ν := by
  apply le_trans _ (cell_width hv hv' hk)
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity,(div_le_iff₀ hv).mpr (by rw [mul_comm]; exact cell_scale hv hk)⟩

theorem width_pressure : 1 ≤ ν * target K ν * (width0 K ν:ℝ) := by
  have he := mul_le_mul_of_nonneg_left (one_le_logCell hk hv hv' : 1 ≤ logCell K ν)
    (by positivity : 0 ≤ ν^2 * (width0 K ν:ℝ))
  unfold target
  linarith only [he,width_scale hv hk]

theorem width_particles : 1 ≤ target K ν * (width0 K ν:ℝ)^2 := by
  have hm := zero_lt_one.trans_le (one_le_logCell hk hv hv')
  have hp : 0 < target K ν := mul_pos hv hm
  have he : ν ≤ (width0 K ν:ℝ) := by linarith only [hv',width0_ge K ν]
  linarith only [width_pressure hv hv' hk,mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ target K ν * (width0 K ν:ℝ))]

theorem width_log : Real.log (2*(width0 K ν:ℝ)) ≤ 5 * logCell K ν := by
  have hs := cell_four hk hv hv'
  have h1 : (4:ℝ) ≤ (cell K ν:ℝ)^4 := hs.trans
    (le_self_pow₀ (by linarith only [hs]) (by norm_num))
  have h : 2*(width0 K ν:ℝ) ≤ (cell K ν:ℝ)^5 := by
    unfold width0 side index
    push_cast
    rw [pow_succ]
    linarith only [h1,mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (cell K ν:ℝ)^4)]
  have he := Real.log_le_log (by linarith only [width0_ge K ν]) h
  rw [Real.log_pow,Nat.cast_ofNat] at he
  exact he

theorem width_cap : cap (width0 K ν) ≤ 24 * logCell K ν := by
  unfold cap
  linarith only [width_log hv hv' hk,one_le_logCell hk hv hv']

end AH.Block
