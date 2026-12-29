module

public import Pairing.TrioUniform
public import Pairing.PricingTerms
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choose an error bound larger than one tick and summable against the bin count -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Census.Group.Trio
open Filter Topology Sweep Sweep.Panel


variable {A K q W : ℕ}

def precision (A K : ℕ) : ℝ := 8*(runLength A:ℝ)/2^K

theorem precision_pos (A K : ℕ) : 0 < precision A K := by
  unfold precision runLength
  positivity

theorem Sizes.cadence (s : Sizes A K q W) : (4/3)/(q:ℝ) ≤ precision A K := by
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr s.many
  have h : (2:ℝ)^K ≤ 4*((runLength A:ℝ)*q) := by
    exact_mod_cast s.high
  unfold precision
  rw [div_le_div_iff₀ hq (by positivity)]
  linarith only [h,show 0 < (2:ℝ)^K by positivity]

theorem precision_zero (A : ℕ) : Tendsto (precision A) atTop (𝓝 0) :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_div_atTop (8*(runLength A:ℝ))

theorem count_zero (c : ℝ) :
    Tendsto (fun k : ℕ => (k:ℝ)*(c/2^k)) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 1
    (by norm_num : (1:ℝ) < 2)).mul_const c
  rw [zero_mul] at h
  exact h.congr' (Eventually.of_forall fun _ => by ring)

theorem precision_fixed (d k M A : ℕ) (H : ℝ) :
    Tendsto (fun K => fixedFee d k M K H (precision A K)) atTop (𝓝 0) := by
  have ha := (count_zero (8*(runLength A:ℝ))).const_mul 6
  have hb := (((precision_zero A).const_mul (10*(d:ℝ))).mul_const (k:ℝ)).mul_const H
  have hc := ((((precision_zero A).const_mul 5).const_add 1).const_mul (2*(d:ℝ))).mul_const (M:ℝ)
  have h := (ha.add hb).add (hc.mul (count_zero (2*H)))
  simp only [mul_zero,zero_mul,add_zero] at h
  exact h.congr' (Eventually.of_forall fun _ => by unfold fixedFee precision; ring)

theorem precision_bins (d R N A B : ℕ) (E : ℝ) :
    Tendsto (fun K => Pricing.bins d R N (K+B) E (precision A K)) atTop (𝓝 0) := by
  have ha := ((precision_zero A).const_mul 8).mul_const E
  have hb := (count_zero (2*E)).comp (tendsto_add_atTop_nat B)
  have hc := ((precision_zero A).const_mul 12).const_mul (N:ℝ)
  have h := (((ha.add hb).const_mul (costFactor d R)).const_mul 4).add hc
  simp only [mul_zero,zero_mul,add_zero] at h
  exact h

end AH.Census.Group.Trio
