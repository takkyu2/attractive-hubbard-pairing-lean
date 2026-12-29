module

public import Pairing.MotionCenter
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Bounding the real part of a Fourier coefficient by a Gaussian with two errors -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {r s : Dir I → ℝ} {t q σ T : ℝ}
variable {p : I → ℝ} {v : I → ℤ}

theorem first_moment {a : ℝ} (hs : 0 < σ) (ht : 2*σ^2 ≤ T) (ha : 0 ≤ a) (hq : 0 ≤ q) :
    Real.exp (-T * a) * (2*q*a) ≤ 2*q/σ^2 * Real.exp (-σ^2*a) := by
  have h : σ^2*a * Real.exp (-T*a) ≤ Real.exp (-σ^2*a) := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (show σ^2*a ≤ Real.exp (σ^2*a) by linarith only [Real.add_one_le_exp (σ^2*a)])
      (Real.exp_pos _).le)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right ht ha])
  exact le_trans (le_of_eq (by field_simp : Real.exp (-T*a) * (2*q*a) =
    2*q/σ^2 * (σ^2*a * Real.exp (-T*a)))) (mul_le_mul_of_nonneg_left h (by positivity))

theorem real_projection {x : ℝ} {a b c : ℂ} {r s : ℝ} (hc : ‖c‖ = 1)
    (ha : ‖(x:ℂ) * c - a‖ ≤ r) (hb : ‖a - b‖ ≤ s) :
    x ≤ (b * conj c).re + r + s := by
  have e : c * conj c = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hc,one_pow,Complex.ofReal_one]
  have h : ‖(x:ℂ) - b * conj c‖ ≤ r+s := by
    rw [show (x:ℂ)-b*conj c = ((x:ℂ)*c-b)*conj c by rw [sub_mul,mul_assoc,e,mul_one],
      norm_mul,Complex.norm_conj,hc,mul_one]
    exact (norm_sub_le_norm_sub_add_norm_sub _ a _).trans (add_le_add ha hb)
  have hm := (Complex.abs_re_le_norm _).trans h
  rw [Complex.sub_re,Complex.ofReal_re] at hm
  linarith only [(abs_le.mp hm).2]

variable [Fintype B] {u : B → ℝ}
local notation "Θ" => ∑ b, u b

theorem at_frequency (k : Torus I L)
    (hr : ∀ j, 0 ≤ drift p j) (hu : ∀ b, 0 ≤ u b)
    (hl : ∀ b, u b*intensity (drift p) ≤ 1) (hs : 0 < σ) (ht : 2*σ^2 ≤ Θ)
    (hv : ∀ i, 2*Θ*p i = (v i:ℝ)) (hq : 0 ≤ q) (hV : ∀ i, |(v i:ℝ)| ≤ q) :
    Real.exp (-Θ*dispersion k) ≤
      ((∏ b, factor g (drift p) k (u b)) * conj (mode g k (project g v))).re +
        2*q/σ^2 * Real.exp (-σ^2 * dispersion k) + loss (drift p) u := by
  apply real_projection (mode_norm g _ _) _ (mesh_error g hr hu hl k)
  rw [centered g k hv,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),norm_sub_rev]
  exact (mul_le_mul_of_nonneg_left (offset_phase g k hV) (Real.exp_pos _).le).trans
    (first_moment hs ht (dispersion_nn _) hq)

end AH.Census.Group.Heat.Motion
