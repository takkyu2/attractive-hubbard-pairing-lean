module

public import Pairing.Annulus
public import Pairing.SmoothPressure
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Annular correlation estimate before choosing the slope -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Block
open Planar

variable {n : ℕ} {t U β ν K u : ℝ}
local notation "J" => scale t U
local notation "m" => chem 2 t U ν
local notation "M" => logCell K ν
local notation "ρ" => target K ν
local notation "W" => width0 K ν

theorem annular (x y : Plane n) (h : Region t U ν β) (hk : 4 ≤ K) {d : ℕ}
    (hs : 2*W ≤ d) (hr : d+2*W ≤ R (y-x)) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    G (square n) t U m β x y ≤ 100000*ρ *
      Real.exp (-2*u*(harmonicSum d - harmonicSum (2*W)) +
        3200000000*(β*J)*ρ*u^2*harmonicSum d) := by
  let v := fun z => annulus (2*W) d u (z-x)
  let k := 400000000*(β*J)*ρ*Dirichlet (square n) v
  have hm := one_le_logCell hk h.hν h.one
  have hp : 0 < ρ := mul_pos h.hν (zero_lt_one.trans_le hm)
  have hj := Jpos h
  have hb := (cold2 h).hβ
  have hw : W ≤ side n := by have := R_size (y-x); omega
  have hν : 1 ≤ ν*((2*W:ℕ):ℝ) := by
    push_cast
    have e := mul_le_mul_of_nonneg_right (show ν^2 ≤ 2*ν by nlinarith only [h.hν,h.one])
      (Nat.cast_nonneg (α := ℝ) W)
    linarith only [e,width_scale h.hν hk]
  have hv : ∀ a, |grad (square n) (v+v) a| ≤ ν := annulus_small hs hu hu' h.hν hν x
  have he : Dirichlet (square n) v ≤ 8*u^2*harmonicSum d := by
    unfold v
    rw [energy_origin]
    exact annulus_energy hs n u
  have he' : 0 ≤ Dirichlet (square n) v := sum_nonneg fun _ _ => sq_nonneg _
  have h0 : 1 ≤ Real.exp k := Real.one_le_exp_iff.mpr (by unfold k; positivity)
  have hq := averaged_upper h hk hw (smooth (lift n (l := index K ν)) v) x y h0
    (endpoints x y u hs hr) (patch_pressure h hk hw v hv)
  apply hq.trans
  rw [mul_left_comm,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  apply add_le_add le_rfl
  unfold k
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (β*J)*ρ)]

theorem near_log (h : Region t U ν β) (hk : 4 ≤ K) {r : ℕ} (hr : r ≤ 4*W) :
    Real.log (1+(r:ℝ)) ≤ 10*M := by
  have he : (r:ℝ) ≤ 4*(W:ℝ) := by exact_mod_cast hr
  have e : 1+(r:ℝ) ≤ (2*(W:ℝ))^2 := by nlinarith only [he,width0_ge K ν]
  have h' := Real.log_le_log (by positivity) e
  rw [Real.log_pow,Nat.cast_ofNat] at h'
  linarith only [h',width_log h.hν h.one hk]

theorem far_log {r d : ℕ} (hr : r ≤ 2*d) : Real.log (1+(r:ℝ)) ≤ 4*harmonicSum d := by
  have he : (r:ℝ) ≤ 2*(d:ℝ) := by exact_mod_cast hr
  have e : 1+(r:ℝ) ≤ (1+(d:ℝ))^2 := by nlinarith only [he,sq_nonneg (d:ℝ)]
  have h' := Real.log_le_log (by positivity) e
  rw [Real.log_pow,Nat.cast_ofNat] at h'
  linarith only [h',harmonic_log d]

theorem slope (h : Region t U ν β) (hk : 4 ≤ K) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ 40*u*M ≤ 1 ∧ 3200000000*(β*J)*ρ*u ≤ 1 ∧
      u/4 = 1/(16000000000*(β*J)*ρ) := by
  have hm := one_le_logCell hk h.hν h.one
  have hp : 0 < ρ := mul_pos h.hν (zero_lt_one.trans_le hm)
  have hj := Jpos h
  have hb := (cold2 h).hβ
  let u := 1/(4000000000*(β*J)*ρ)
  have hu : 0 < u := by unfold u; positivity
  have h1 : 4000000000*(β*J)*ρ*u = 1 := by unfold u; field_simp
  have h2 : 40*u*M ≤ 1 := by
    have e := mul_le_mul_of_nonneg_right h.two
      (mul_nonneg (zero_lt_one.trans_le hm).le hu.le)
    change 4000000000*(β*J)*(ν*M)*u = 1 at h1
    linarith only [e,h1]
  exact ⟨u,hu,by linarith only [h2,mul_le_mul_of_nonneg_left hm hu.le],h2,
    by linarith only [h1],by unfold u; ring⟩

end AH.Block
