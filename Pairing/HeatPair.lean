module

public import Pairing.WalkSpectrum
public import Pairing.Gaussian
public import Pairing.BridgeWord
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Splitting off the waiting mass in a tilted nearest-neighbour step -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

theorem tilted_pair {z : ℂ} (hz : ‖z‖ = 1) (t : ℝ) :
    ‖2 + (Real.exp t : ℂ) * z + (Real.exp (-t) : ℂ) * conj z‖ =
      Real.exp t + Real.exp (-t) + 2 - ‖z - 1‖^2 := by
  have h : z * conj z = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz,one_pow,Complex.ofReal_one]
  have e : (Real.exp t : ℂ) * (Real.exp (-t) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero,Complex.ofReal_one]
  let a : ℂ := Real.exp t
  let b : ℂ := Real.exp (-t)
  change a*b = 1 at e
  have h₁ : 2 + a*z + b*conj z = conj z * b * (a*z+1)^2 := by
    linear_combination - (a*z+2)*z*conj z * e - (a*z+2)*h
  rw [h₁,norm_mul,norm_mul,Complex.norm_conj,hz,one_mul,norm_pow]
  unfold b
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_add,
    Complex.ofReal_ofNat,Complex.sq_norm,← Complex.mul_conj,map_add,map_one,map_mul]
  have ha : conj a = a := Complex.conj_ofReal _
  rw [ha,sub_eq_add_neg,add_assoc,← sub_eq_add_neg,← modesum hz]
  change b * ((a*z+1) * (a*conj z+1)) = a+b+(z+conj z)
  linear_combination (a*z*conj z+z+conj z)*e + a*h

theorem tilted_bound {z : ℂ} (hz : ‖z‖ = 1) {t : ℝ} (ht : |t| ≤ 1) :
    ‖2 + (Real.exp t : ℂ) * z + (Real.exp (-t) : ℂ) * conj z‖ ≤
      4 + 2*t^2 - ‖z - 1‖^2 := by
  rw [tilted_pair hz]
  linarith only [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le ht)).2,
    (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (show |-t| ≤ 1 by rwa [abs_neg]))).2]

end AH.Census.Group.Heat
