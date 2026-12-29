module

public import Pairing.HeatFourier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pointwise Gaussian smoothing with an arbitrary small exponential tilt -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {ξ : I → ℝ} {t : ℝ}

local notation "d₀" => (Fintype.card I : ℝ)
variable [Fintype B] {u : B → ℝ} {σ : ℝ}
local notation "Θ" => ∑ b, u b

theorem multiplier_prod (k : Torus I L) (hξ : ∀ i, |ξ i| ≤ 1)
    (hu : ∀ b, 0 ≤ u b) (hl : ∀ b, 2*d₀*u b ≤ 1) :
    ‖∏ b, multiplier g k (u b) ξ‖ ≤ Real.exp (Θ * (cost ξ - dispersion k)) := by
  rw [norm_prod,Finset.sum_mul,Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun b _ => multiplier_le g k hξ (hu b) (hl b))

theorem volume_cancel {A P : ℝ} {d : ℕ}
    (h : (L:ℝ)^d * P ≤ A * (8 * L / σ)^d) : P ≤ A * (8 / σ)^d := by
  have hL : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
  apply le_of_mul_le_mul_left _ (pow_pos hL d)
  exact h.trans_eq (by rw [show (8:ℝ)*L/σ = L*(8/σ) by ring,mul_pow]; ring)

include g in
theorem envelope (hξ : ∀ i, |ξ i| ≤ 1)
    (hu : ∀ b, 0 ≤ u b) (hl : ∀ b, 2*d₀*u b ≤ 1)
    (hs : 0 < σ) (hL : σ ≤ L) (hd : σ^2 ≤ Θ) (y : X) :
    kernel δ u ξ y ≤ Real.exp (Θ * cost ξ) * (8 / σ)^Fintype.card I := by
  apply volume_cancel (L := L)
  have e := norm_sum_le (univ : Finset (Torus I L))
    (fun k => (∏ b, multiplier g k (u b) ξ) * conj (mode g k y))
  rw [transform,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (kernel_nn hu _ _)] at e
  refine e.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (gaussian I hs hL) (Real.exp_pos _).le))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro k _
  rw [norm_mul,Complex.norm_conj,mode_norm,mul_one,← Real.exp_add]
  apply (multiplier_prod g k hξ hu hl).trans
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_right hd (dispersion_nn k)]

end AH.Census.Group.Heat
