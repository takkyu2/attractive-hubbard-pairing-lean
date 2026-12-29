module

public import Pairing.RoundPace
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Telescope for the cubic kernel on a unit time lattice -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

theorem root_step {t : ℝ} (ht : 1 ≤ t) :
    1 / (Real.sqrt t)^3 ≤ 6*(1 / Real.sqrt t - 1 / Real.sqrt (t+1)) := by
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have h : Real.sqrt (t+1) ≤ 2*Real.sqrt t := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by rw [mul_pow,Real.sq_sqrt ht'.le]; linarith⟩
  have e : (Real.sqrt (t+1) - Real.sqrt t) * (Real.sqrt (t+1) + Real.sqrt t) = 1 := by
    rw [mul_comm,← sq_sub_sq,Real.sq_sqrt (by positivity),Real.sq_sqrt ht'.le]
    ring
  rw [show 1 / Real.sqrt t - 1 / Real.sqrt (t+1) =
    1 / (Real.sqrt t * Real.sqrt (t+1) * (Real.sqrt (t+1) + Real.sqrt t)) by
      field_simp
      nlinarith only [e]]
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ 1 * (Real.sqrt t * (2*Real.sqrt t) * (2*Real.sqrt t + Real.sqrt t)) := by
      gcongr
    _ = _ := by ring

theorem root_series {a : ℝ} (ha : 1 ≤ a) (n : ℕ) :
    ∑ j ∈ range n, 1/(Real.sqrt (max a (j:ℝ)))^3 ≤ 48 / Real.sqrt a := by
  have ha' : 0 < a := zero_lt_one.trans_le ha
  let f (j : ℕ) := 1 / Real.sqrt (a+j)
  have h (j : ℕ) : 1/(Real.sqrt (max a (j:ℝ)))^3 ≤ 48 * (f j - f (j+1)) := by
    have hm : 0 < max a (j:ℝ) := ha'.trans_le (le_max_left ..)
    have hb : Real.sqrt (a+j) ≤ 2 * Real.sqrt (max a (j:ℝ)) := by
      rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt hm.le]
      exact ⟨by positivity,by linarith only [hm,le_max_left a (j:ℝ),le_max_right a (j:ℝ)]⟩
    have hh := root_step (t := a+j) (ha.trans (le_add_of_nonneg_right (by positivity)))
    have hh' : 1 / (Real.sqrt (max a (j:ℝ)))^3 ≤ 8 * (1 / (Real.sqrt (a+j))^3) := by
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [pow_le_pow_left₀ (Real.sqrt_nonneg _) hb 3]
    dsimp only [f]
    rw [Nat.cast_add,Nat.cast_one,← add_assoc]
    linarith only [hh,hh']
  apply (sum_le_sum fun j _ => h j).trans
  rw [← Finset.mul_sum,sum_range_sub']
  dsimp only [f]
  rw [Nat.cast_zero,add_zero]
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by norm_num : (0:ℝ) ≤ 48)).trans_eq (by ring)

end AH.Census.Group.Heat.Motion
