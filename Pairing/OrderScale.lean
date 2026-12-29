module

public import Pairing.OrderDomain
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Explicit lower coefficients independent of the dilute density -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Ordered
open Filter Topology Mosaic.Atlas Mosaic.Atlas.Design Mosaic.Atlas.Design.Dilute Mosaic.Atlas.Design.Dilute.Schedule Census.Group

variable {t U ν β μ K ε c : ℝ} {l : ℕ}

open QXY.Dipole

def span (K : ℝ) := 16*(K+1)
def coefficient3 (K : ℝ) := min (1 / 12800000) ((1/2)/(2178*span K^3*2)/2)
def coefficient2 (K : ℝ) := min (1 / 12800000) (floor2 (span K))

theorem span_pos (hk : 10^25 ≤ K) : 0 < span K := by unfold span; linarith only [hk]

theorem coefficient3_pos (hk : 10^25 ≤ K) : 0 < coefficient3 K := by
  have := span_pos hk
  unfold coefficient3
  positivity

theorem coefficient2_pos (hk : 10^25 ≤ K) : 0 < coefficient2 K :=
  lt_min (by norm_num) (floor2_pos (span_pos hk))

theorem Small.control {I : Type} [Fintype I] {P : Design I K} {H ξ : ℝ}
    (h : Small K ν) (V : P.Dilute H ξ ν) : V.σ * Real.sqrt ν ≤ span K := by
  have hk : 0 < K := by linarith only [h.scale]
  have hu := Real.sqrt_pos.mpr h.pos
  have hl := Real.sqrt_le_one.mpr (by linarith only [h.tiny] : ν ≤ 1)
  have he : (cell K ν:ℝ) * Real.sqrt ν ≤ K+1 := by
    refine (mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ K/Real.sqrt ν)).le hu.le).trans ?_
    rw [add_mul,div_mul_cancel₀ _ hu.ne',one_mul]
    exact add_le_add_right hl _
  refine (mul_le_mul_of_nonneg_right V.season.small hu.le).trans ?_
  rw [V.season.width]
  unfold span
  push_cast
  linarith only [he]

theorem Small.bound3 {σ : ℝ} (h : Small K ν) (hs : 1 ≤ σ)
    (hu : σ*Real.sqrt ν ≤ span K) :
    coefficient3 K * (Real.sqrt ν)^3 ≤ (1/2)/(2178*σ^3*2)/2 := by
  have hp := zero_lt_one.trans_le hs
  have hv := h.pos
  have hk := span_pos h.scale
  refine (mul_le_mul_of_nonneg_right (min_le_right (1/12800000) ((1/2)/(2178*span K^3*2)/2)) (by positivity : 0 ≤ (Real.sqrt ν)^3)).trans ?_
  have he := pow_le_pow_left₀ (by positivity) hu 3
  rw [mul_pow] at he
  field_simp
  rwa [mul_comm]

theorem Small.bound2 {σ : ℝ} (h : Small K ν) (hs : 1 ≤ σ)
    (hu : σ*Real.sqrt ν ≤ span K) : coefficient2 K * ν ≤ floor2 σ := by
  have hp := zero_lt_one.trans_le hs
  have hv := h.pos
  have hk := span_pos h.scale
  have hq := reward_pos 192
  refine (mul_le_mul_of_nonneg_right (min_le_right (1/12800000) (floor2 (span K))) hv.le).trans ?_
  have he := pow_le_pow_left₀ (by positivity) hu 2
  rw [mul_pow,Real.sq_sqrt hv.le] at he
  unfold floor2
  field_simp
  rwa [mul_comm]

theorem Small.close3 (h : Small K ν) : coefficient3 K * (Real.sqrt ν)^3 ≤ ν/12800000 := by
  have hv := h.pos
  have hl := Real.sqrt_le_one.mpr (by linarith only [h.tiny] : ν ≤ 1)
  rw [pow_succ,Real.sq_sqrt hv.le]
  exact (mul_le_mul (min_le_left ..) (mul_le_of_le_one_right hv.le hl) (by positivity)
    (by norm_num : (0:ℝ) ≤ 1/12800000)).trans_eq (by ring)

theorem Small.close2 (h : Small K ν) (r : ℕ) :
    coefficient2 K * ν * (1+(r:ℝ))^(-exponent) ≤ target K ν / 12800000 := by
  have hv := h.pos
  have hc := coefficient2_pos h.scale
  have hn : (1+(r:ℝ))^(-exponent) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by simp) (neg_nonpos.mpr exponent_pos.le)
  have he : ν ≤ target K ν := le_mul_of_one_le_right hv.le
    (one_le_logCell h.base hv (by linarith only [h.tiny]))
  exact (mul_le_of_le_one_right (by positivity) hn).trans
    ((mul_le_mul (min_le_left ..) he hv.le (by norm_num : (0:ℝ) ≤ 1/12800000)).trans_eq (by ring))

end AH.Ordered
