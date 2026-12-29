module

public import Pairing.MotionAxis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform on-diagonal bound for any asymmetric walk -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {r s : Dir I → ℝ} {t q σ T : ℝ}
local notation "d₀" => (Fintype.card I : ℝ)
variable [Fintype B] {u : B → ℝ}
local notation "Θ" => ∑ b, u b

theorem decay_prod (hr : ∀ j, q ≤ r j) (hq : 0 ≤ q)
    (hu : ∀ b, 0 ≤ u b) (hl : ∀ b, 2*d₀*u b*q ≤ 1) (k : Torus I L) :
    ‖∏ b, factor g r k (u b)‖ ≤ Real.exp (-(Θ*q)*dispersion k) := by
  rw [norm_prod,Finset.sum_mul,← sum_neg_distrib,Finset.sum_mul,Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun b _ => factor_decay g hr hq (hu b) (hl b) k)

include g in
theorem upper (hr : ∀ j, q ≤ r j) (hq : 0 ≤ q)
    (hu : ∀ b, 0 ≤ u b) (hl : ∀ b, 2*d₀*u b*q ≤ 1)
    (hs : 0 < σ) (hL : σ ≤ L) (hd : σ^2 ≤ Θ*q) (y : X) :
    massAt δ r u y ≤ (8/σ)^Fintype.card I := by
  rw [← one_mul ((8/σ)^Fintype.card I)]
  apply volume_cancel (L := L)
  rw [one_mul]
  have e := norm_sum_le (univ : Finset (Torus I L))
    (fun k => (∏ b, factor g r k (u b)) * conj (mode g k y))
  rw [invert,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (massAt_nn (fun j => hq.trans (hr j)) hu _)] at e
  refine e.trans (le_trans ?_ (gaussian I hs hL))
  apply sum_le_sum
  intro k _
  rw [norm_mul,Complex.norm_conj,mode_norm,mul_one]
  exact (decay_prod g hr hq hu hl k).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hd) (dispersion_nn k)))

end AH.Census.Group.Heat.Motion
