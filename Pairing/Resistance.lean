module

public import Pairing.Characters
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Pointwise differences controlled by bond gradients -/

@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate Real
namespace AH.Spectral
variable {n : ℕ} [NeZero n] {I : Type} [Fintype I]

def resistance (I : Type) [Fintype I] (n : ℕ) [NeZero n] :=
  4 * (∑ k : Torus I n, (dispersion k)⁻¹) / Fintype.card (Torus I n)

theorem resistance_nonneg (I : Type) [Fintype I] (n : ℕ) [NeZero n] :
    0 ≤ resistance I n :=
  div_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun _ _ =>
    inv_nonneg.mpr (dispersion_nn _))) (by positivity)

theorem frequency_diff (f : Torus I n → ℂ) (x y k : Torus I n) :
    ‖ft f k * conj (wave k x) - ft f k * conj (wave k y)‖ ≤
      2 * ((Real.sqrt (dispersion k))⁻¹ * (‖ft f k‖ * Real.sqrt (dispersion k))) := by
  by_cases hk : k = 0
  · subst k
    simp only [wave_zero',sub_self,norm_zero]
    positivity
  have he := Real.sqrt_pos.mpr (dispersion_pos hk)
  apply (norm_sub_le ..).trans
  rw [norm_mul,norm_mul,RCLike.norm_conj,RCLike.norm_conj,wave_norm,wave_norm]
  field_simp
  linarith

theorem difference (f : Torus I n → ℂ) (x y : Torus I n) :
    ‖f x - f y‖^2 ≤ resistance I n * dirichlet f := by
  have hn : 0 < (Fintype.card (Torus I n) : ℝ) := by positivity
  have h := (norm_sum_le univ (fun k => ft f k * conj (wave k x) -
    ft f k * conj (wave k y))).trans (sum_le_sum fun k _ => frequency_diff f x y k)
  rw [sum_sub_distrib,inversion,inversion,← mul_sub,norm_mul,Complex.norm_natCast,
    ← Finset.mul_sum] at h
  have hu := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow,mul_pow] at hu
  have e := sum_mul_sq_le_sq_mul_sq univ
    (fun k : Torus I n => (Real.sqrt (dispersion k))⁻¹)
    (fun k => ‖ft f k‖ * Real.sqrt (dispersion k))
  simp only [inv_pow,mul_pow,Real.sq_sqrt (dispersion_nn _),parseval_energy] at e
  have hw := hu.trans (mul_le_mul_of_nonneg_left e (sq_nonneg 2))
  rw [resistance]
  field_simp
  simp only [one_div]
  apply le_of_mul_le_mul_left _ hn
  linarith only [hw]

theorem real_difference (f : Torus I n → ℝ) (x y : Torus I n) :
    (f x - f y)^2 ≤ resistance I n *
      (∑ i, ∑ z, (f (z+axis n i) - f z)^2) := by
  simpa only [dirichlet,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs] using
    difference (fun z => (f z : ℂ)) x y

end AH.Spectral
