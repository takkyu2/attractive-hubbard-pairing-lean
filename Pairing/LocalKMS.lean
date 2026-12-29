module

public import Pairing.ThermalTransport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local transition inequality at exchange scale, valid at finite hopping -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Effective
open GibbsTrace Rotation

theorem compare_scalar {c z x y a b u v e : ℝ} (hc : 1 ≤ c) (he : 0 ≤ e)
    (hx : |x-a| ≤ e) (hy : |y-b| ≤ e) (hu : |u-v| ≤ e)
    (hi : (1-z)*x ≤ c*u + Real.exp (-z)*y) :
    (1-z)*a ≤ c*v + Real.exp (-z)*b +
      c*((1+|1-z|+Real.exp (-z))*e) := by
  have hp := Real.exp_pos (-z)
  have h₁ := (abs_le.mp hu).2
  have h₂ := (abs_le.mp hy).2
  have hv : -((1-z)*(x-a)) ≤ |1-z| * e :=
    (neg_le_abs _).trans ((abs_mul ..).le.trans (mul_le_mul_of_nonneg_left hx (abs_nonneg _)))
  linarith only [hi,hv,mul_le_mul_of_nonneg_left h₁ (show 0 ≤ c by linarith only [hc]),
    mul_le_mul_of_nonneg_left h₂ hp.le,
    mul_le_mul_of_nonneg_right hc (show 0 ≤ (|1-z|+Real.exp (-z))*e by positivity)]

theorem prob_transition {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {T : SqR ι} (h : T.IsSymm) {β J : ℝ} (hb : 0 < β) (hj : 0 < J)
    (B : SqR ι) (z : ℝ) :
    (1-z)*ev T β (Bᵀ*B) ≤
      β*J*(ev T β (Bᵀ*ad T B)/J) + Real.exp (-z)*ev T β (B*Bᵀ) := by
  have he := Gibbs_change h.eq h.eq B hb (-z/β)
  rw [add_sub_cancel_right,mul_div_cancel₀ _ hb.ne',← sub_eq_add_neg,← ad,← ev,← ev,← ev] at he
  rw [show β*J*(ev T β (Bᵀ*ad T B)/J) = β*ev T β (Bᵀ*ad T B) by field_simp]
  exact he

variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I] (δ : I → X)
  {w : Arc X I → ℝ} {a : X → ℝ} {A : Op X} {t U ν β r : ℝ} {S : Finset X}
  (hd : Fintype.card I = 2 ∨ Fintype.card I = 3) (hw : Admissible w a)
  (h : Region t U ν β) (ha : Bound A r) (hr : 0 ≤ r)
  (hδ : Simple δ) (hl : Away S A) (hp : Preserves A)

local notation "T" => deformed δ t U w a
local notation "J" => scale t U
include hd hw h ha hr hδ hl hp

theorem local_transition (z : ℝ) :
    (1-z)*ev T β (Aᵀ*A) ≤
      β*J*ev T β (Aᵀ * ad (effective δ w a) A) + Real.exp (-z)*ev T β (A*Aᵀ) +
      β*J*((1+|1-z|+Real.exp (-z))*tariff S.card (t/U) r) := by
  have hc := h.window.cold hd
  have ht := deformed_symm δ t U w a hw.rev_eq
  obtain ⟨hm,hm'⟩ := dressed_mass δ hd hw h ha hr S
  have he := dressed_energy δ hd hw h ha hr hδ hl hp
  apply compare_scalar hc.low _ hm hm' he (prob_transition ht hc.hβ hc.Jpos _ z)
  have := h.ht
  have := h.hU
  unfold tariff
  positivity

end AH.Effective
