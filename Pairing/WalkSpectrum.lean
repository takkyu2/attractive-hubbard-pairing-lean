module

public import Pairing.OneBody
public import Pairing.Fold
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Fourier spectrum of the auxiliary one-particle walk -/

@[expose] public section
noncomputable section
open Classical Matrix Finset NormedSpace
open scoped ComplexConjugate
namespace AH.Spectral
open Walk

theorem modesum {z : ℂ} (h : ‖z‖ = 1) :
    z + conj z = 2 - (↑(‖z-1‖^2) : ℂ) := by
  have e : z * conj z = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h,one_pow,Complex.ofReal_one]
  rw [Complex.sq_norm,← Complex.mul_conj,map_sub,map_one]
  linear_combination e

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I] {L : ℕ} [NeZero L]
  {δ : I → X} (g : Grid δ L)

def mode (k : Torus I L) (x : X) := wave k (g.lay.symm x)

omit [Fintype X] in
theorem mode_norm (k : Torus I L) (x : X) : ‖mode g k x‖ = 1 := wave_norm ..

omit [Fintype X] in
theorem mode_pair (k : Torus I L) (x : X) (i : I) :
    mode g k (near δ x (i,true)) + mode g k (near δ x (i,false)) =
      (2 - (↑(‖ZMod.stdAddChar (k i)-1‖^2) : ℂ)) * mode g k x := by
  have hv : g.lay.symm (δ i) = axis L i := by rw [← g.along,g.lay.symm_apply_apply]
  have hn : ‖ZMod.stdAddChar (k i)‖ = 1 := Circle.norm_coe _
  simp only [mode, near, offset,Bool.false_eq_true,↓reduceIte,map_add,map_neg,hv,wave_add,
    ← wave_conj,wave_axis,← modesum hn]
  ring

omit [Fintype X] in
theorem mode_adj (k : Torus I L) (x : X) :
    (∑ j : Dir I, mode g k (near δ x j)) =
      (2 * Fintype.card I - (dispersion k : ℂ)) * mode g k x := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,mode_pair,← Finset.sum_mul,
    sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,dispersion,Complex.ofReal_sum]
  ring

theorem mode_B (k : Torus I L) (τ z : ℝ) (x : X) :
    actOn (B δ τ z) (mode g k) x = (-z - τ * dispersion k) • mode g k x := by
  rw [B_act,mode_adj]
  simp only [Complex.real_smul,rate,Complex.ofReal_add,Complex.ofReal_neg,Complex.ofReal_sub,
    Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_natCast]
  ring

theorem diagonal_fourier (A : Matrix X X ℝ) (x : X) :
    (∑ k, actOn A (mode g k) x * conj (mode g k x)) =
      (Fintype.card X : ℂ) * A x x := by
  have he (y : X) : (∑ k, mode g k y * conj (mode g k x)) =
      if y = x then (Fintype.card X : ℂ) else 0 := by
    simp only [mode,orthogonal,g.lay.symm.injective.eq_iff,Fintype.card_congr g.lay.toEquiv]
  simp only [actOn, Finset.sum_mul, Complex.real_smul,mul_assoc]
  rw [sum_comm]
  simp only [← Finset.mul_sum,he,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
  ring

include g in
theorem diagonal_B (τ z : ℝ) (x : X) :
    (Fintype.card X : ℝ) * exp (B δ τ z) x x =
      ∑ k : Torus I L, Real.exp (-z-τ*dispersion k) := by
  have he := diagonal_fourier g (exp (B δ τ z)) x
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,← he,Complex.ofReal_sum]
  refine sum_congr rfl ?_
  intro k _
  rw [act_exp _ _ _ (mode_B g k τ z),Complex.real_smul,mul_assoc,Complex.mul_conj,
    Complex.normSq_eq_norm_sq, mode_norm, one_pow,Complex.ofReal_one,mul_one]

include g in
theorem heat_trace (τ z : ℝ) :
    (exp (B δ τ z)).trace = Real.exp (-z) * ∑ k : Torus I L, Real.exp (-τ * dispersion k) := by
  have he := sum_congr (s₁ := univ) rfl (fun x _ => diagonal_B g τ z x)
  simp only [← Finset.mul_sum,sum_const,card_univ,nsmul_eq_mul,sub_eq_add_neg,← neg_mul,
    Real.exp_add] at he
  rw [mul_left_comm (Real.exp (-z))] at he
  exact mul_left_cancel₀ (by positivity : (Fintype.card X : ℝ) ≠ 0) he

end AH.Spectral
