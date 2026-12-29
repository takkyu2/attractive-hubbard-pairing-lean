module

public import Pairing.MotionFFT
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Decay from a common symmetric part of all the rates -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {r s : Dir I → ℝ} {t q σ T : ℝ}
local notation "d₀" => (Fintype.card I : ℝ)

theorem dispersion_le (k : Torus I L) : dispersion k ≤ 4*d₀ := by
  have he (i : I) : ‖ZMod.stdAddChar (k i)-1‖ ≤ 2 :=
    (norm_sub_le _ _).trans_eq (by
      rw [show ‖ZMod.stdAddChar (k i)‖ = 1 from Circle.norm_coe _,norm_one]
      ring)
  apply (sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (he i) 2).trans_eq
  rw [sum_const,card_univ,nsmul_eq_mul]
  ring

theorem axis_sum (k : Torus I L) :
    ∑ j, mode g k (AH.offset δ j) = ((2*d₀-dispersion k : ℝ):ℂ) := by
  have he := mode_adj g k 0
  simp only [near,zero_add,show mode g k 0 = 1 by simp [mode],mul_one] at he
  rw [he,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_ofNat]

theorem separate (k : Torus I L) (r : Dir I → ℝ) (q t : ℝ) :
    (1:ℂ)+t*symbol g r k =
      ((1+t*q*(2*d₀-dispersion k):ℝ):ℂ) + t*symbol g (fun j => r j-q) k := by
  simp only [symbol,Complex.ofReal_sub,sub_mul,sum_sub_distrib,← Finset.mul_sum,axis_sum,
    Complex.ofReal_mul,Complex.ofReal_add, Complex.ofReal_one,Complex.ofReal_ofNat,
    Complex.ofReal_natCast]
  ring

theorem factor_decay (hr : ∀ j, q ≤ r j) (hq : 0 ≤ q)
    (ht : 0 ≤ t) (hl : 2*d₀*t*q ≤ 1) (k : Torus I L) :
    ‖factor g r k t‖ ≤ Real.exp (-(t*q)*dispersion k) := by
  have h : 0 ≤ 1+t*q*(2*d₀-dispersion k) := by
    linarith only [hl,mul_le_mul_of_nonneg_left (dispersion_le k) (mul_nonneg ht hq)]
  have he : intensity (fun j => r j-q) = intensity r - 2*d₀*q := by
    simp only [intensity,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,dir_card,Nat.cast_mul,
      Nat.cast_ofNat]
  rw [factor_form,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    separate g k r q t,show -(t*q)*dispersion k =
      -(intensity r)*t + t*(intensity r-q*dispersion k) by ring,Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg h,abs_of_nonneg ht]
  apply le_trans _ (Real.add_one_le_exp _)
  have hp := symbol_le g (r := fun j => r j-q) (fun j => sub_nonneg.mpr (hr j)) k
  rw [he] at hp
  linarith only [mul_le_mul_of_nonneg_left hp ht]

end AH.Census.Group.Heat.Motion
