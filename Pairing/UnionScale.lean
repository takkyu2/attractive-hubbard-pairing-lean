module

public import Pairing.Perimeter
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The cost of many edits at fixed exchange-time resolution -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral Records Wick Wick.Patch GibbsTrace Panel

variable {N n m l k L a : ℕ}

open Census.Group

variable {t U β b : ℝ}

theorem split_price (hb : 1 ≤ b) (ha : 300 ≤ a) : leak b a ≤ 4 / b^1165 := by
  have hp := zero_lt_one.trans_le hb
  rw [leak]
  calc
    _ ≤ (2*b^163)^2 * b^14 / (b^5)^(300+1) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact pow_le_pow_right₀ (one_le_pow₀ hb) (Nat.add_le_add_right ha 1)
    _ = _ := by field_simp; ring

theorem paid (t β : ℝ) {a m : ℕ} (ha : 300 ≤ a)
    (hb : 1024 ≤ b) (hl : 0 ≤ β*t/(side m:ℝ)) (hc : β*t/(side m:ℝ) ≤ b^101) :
    affordable t β b m a ∧
    4*(allowance t β b m a*(expense t β b m*131072)) ≤ 1/b^800 ∧
    2*allowance t β b m a*(expense t β b m)^2*131072^2 ≤ 1/b^550 := by
  have hb' : 1 ≤ b := by linarith
  have hp : 0 < b := by linarith
  have hw : defectLimit t β m ≤ 9*b^101 := by
    rw [defectLimit]; linarith only [hc,one_le_pow₀ (n := 101) hb']
  have he : expense t β b m ≤ 147*b^242 := by
    rw [expense]
    have hx := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hc 2)
      (by positivity : 0 ≤ 2*b^40)
    linarith only [hx,one_le_pow₀ (n := 242) hb']
  have hz : 0 ≤ expense t β b m := by unfold expense; positivity
  have hs : allowance t β b m a ≤ (4/b^1165)*(9*b^101)*131072 := by
    unfold allowance
    have hv : 0 ≤ defectLimit t β m := by rw [defectLimit]; positivity
    gcongr
    exact split_price hb' ha
  have h₀ : 0 ≤ allowance t β b m a := by
    unfold allowance leak defectLimit; positivity
  have hu : (10:ℝ)^27 ≤ b^9 := by
    have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1024) hb 9
    exact (by norm_num : (10:ℝ)^27 ≤ 1024^9).trans ht
  have hu' (d : ℕ) (h : 9 ≤ d) : (10:ℝ)^27 ≤ b^d :=
    hu.trans (pow_le_pow_right₀ hb' h)
  refine ⟨?_,?_,?_⟩
  · rw [affordable]
    trans 2*((4/b^1165)*(9*b^101)*131072*(147*b^242)*131072^2)
    · gcongr
    field_simp
    linarith only [hu' 822 (by decide)]
  · trans 4*((4/b^1165)*(9*b^101)*131072*(147*b^242*131072))
    · gcongr
    field_simp
    linarith only [hu' 22 (by decide)]
  trans 2*((4/b^1165)*(9*b^101)*131072)*(147*b^242)^2*131072^2
  · gcongr
  field_simp
  linarith only [hu' 30 (by decide)]

theorem exchange_cost (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β)
    (hc : β*scale t U/(side m:ℝ) ≤ dilate t U) :
    β*t/(side m:ℝ) ≤ dilate t U^101 := by
  have hp : 0 < (side m:ℝ) := by unfold side; positivity
  have he := mul_le_mul_of_nonneg_right hc (show 0 ≤ dilate t U^100 by positivity)
  rw [mul_comm (dilate t U),← pow_succ,dilate_spec ht hU] at he
  refine le_trans ?_ he
  rw [scale]; field_simp; linarith

end AH.Sweep.Beacon
