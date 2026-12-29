module

public import Pairing.HeatPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourier estimate for one tilted Poisson step -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {ξ : I → ℝ} {t : ℝ}

local notation "d₀" => (Fintype.card I : ℝ)

def tilt (t : ℝ) (ξ : I → ℝ) (v : Option (Dir I)) :=
  poisson t v * Real.exp (direction ξ v)

def multiplier (k : Torus I L) (t : ℝ) (ξ : I → ℝ) :=
  ∑ v, (tilt t ξ v : ℂ) * mode g k (direction δ v)

def pair (z : ℂ) (t : ℝ) := 2 + (Real.exp t : ℂ) * z + (Real.exp (-t) : ℂ) * conj z

theorem expand (k : Torus I L) (t : ℝ) (ξ : I → ℝ) :
    multiplier g k t ξ = (Real.exp (-(2*d₀)*t) : ℂ) *
      ((↑(1-2*d₀*t : ℝ) : ℂ) + t * ∑ i, pair (ZMod.stdAddChar (k i)) (ξ i)) := by
  have he (i : I) : g.lay.symm (δ i) = axis L i := by rw [← g.along,g.lay.symm_apply_apply]
  simp only [multiplier,Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool,
    tilt,poisson,direction,Option.elim,AH.offset,Bool.false_eq_true,reduceCtorEq,↓reduceIte,
    mode,map_zero,map_neg,he,wave_zero,← wave_conj,wave_axis,Real.exp_zero,
    Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_ofNat,
    mul_one, pair,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Complex.ofReal_natCast,
    mul_assoc,← mul_sum]
  ring

def cost (ξ : I → ℝ) := ∑ i, 2 * (ξ i)^2

theorem pair_sum (k : Torus I L) (hξ : ∀ i, |ξ i| ≤ 1) :
    ‖∑ i, pair (ZMod.stdAddChar (k i)) (ξ i)‖ ≤ 4*d₀ + cost ξ - dispersion k := by
  apply (norm_sum_le _ _).trans
  refine (sum_le_sum fun i _ =>
    tilted_bound (show ‖ZMod.stdAddChar (k i)‖ = 1 from Circle.norm_coe _) (hξ i)).trans_eq ?_
  rw [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_comm]
  rfl

theorem multiplier_le (k : Torus I L) (hξ : ∀ i, |ξ i| ≤ 1)
    (ht : 0 ≤ t) (hl : 2*d₀*t ≤ 1) :
    ‖multiplier g k t ξ‖ ≤ Real.exp (t * (cost ξ - dispersion k)) := by
  rw [expand,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have e : t * (cost ξ - dispersion k) =
      -(2*d₀)*t + t * (2*d₀ + cost ξ - dispersion k) := by ring
  rw [e,Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hl),abs_of_nonneg ht]
  apply le_trans _ (Real.add_one_le_exp _)
  linarith only [mul_le_mul_of_nonneg_left (pair_sum k hξ) ht]

end AH.Census.Group.Heat
