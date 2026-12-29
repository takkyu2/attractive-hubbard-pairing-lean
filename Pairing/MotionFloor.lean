module

public import Pairing.MotionLow
public import Pairing.MotionCompare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Explicit finite-period local lower bound at the mean -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {r s : Dir I → ℝ} {t q σ T : ℝ}
variable {p : I → ℝ} {v : I → ℤ}
variable [Fintype B] {u : B → ℝ}
local notation "Θ" => ∑ b, u b

theorem compare_mean (hr : ∀ j, 0 ≤ drift p j) (hu : ∀ b, 0 ≤ u b)
    (hl : ∀ b, u b*intensity (drift p) ≤ 1)
    (hs : 1 ≤ σ) (hL : σ ≤ L) (ht : 2*σ^2 ≤ Θ) (ht' : Θ ≤ 4*σ^2)
    (hv : ∀ i, 2*Θ*p i = (v i:ℝ)) (hq : 0 ≤ q) (hV : ∀ i, |(v i:ℝ)| ≤ q) :
    (Real.exp (-1)/(16*σ))^Fintype.card I ≤ massAt δ (drift p) u (project g v) +
      2*q/σ^2 * (8/σ)^Fintype.card I + loss (drift p) u := by
  have h₀ : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
  have hs' := zero_lt_one.trans_le hs
  apply le_of_mul_le_mul_left _ (pow_pos h₀ (Fintype.card I))
  apply (trace_lower I hs ht').trans
  apply (sum_le_sum fun k _ => at_frequency g k hr hu hl hs' ht hv hq hV).trans
  rw [sum_add_distrib,sum_add_distrib,← Complex.re_sum,invert,← Complex.ofReal_natCast,
    ← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re,← Finset.mul_sum,sum_const,
    nsmul_eq_mul,card_univ,torus_card,Nat.cast_pow]
  have he := mul_le_mul_of_nonneg_left (gaussian I hs' hL)
    (show 0 ≤ 2*q/σ^2 by positivity)
  rw [show 8*(L:ℝ)/σ = L*(8/σ) by ring,mul_pow] at he
  linarith only [he]

def floorMass (I : Type) [Fintype I] := (Real.exp (-1)/16)^Fintype.card I

def slowness (I : Type) [Fintype I] := floorMass I / (8*8^Fintype.card I)

theorem floor_pos (I : Type) [Fintype I] : 0 < floorMass I := by unfold floorMass; positivity

theorem slow_pos (I : Type) [Fintype I] : 0 < slowness I := by
  unfold slowness floorMass; positivity

local notation "α₀" => floorMass I
local notation "d₁" => Fintype.card I

theorem at_mean (hr : ∀ j, 0 ≤ drift p j) (hu : ∀ b, 0 ≤ u b)
    (hl : ∀ b, u b*intensity (drift p) ≤ 1)
    (hs : 1 ≤ σ) (hL : σ ≤ L) (ht : 2*σ^2 ≤ Θ) (ht' : Θ ≤ 4*σ^2)
    (hv : ∀ i, 2*Θ*p i = (v i:ℝ)) (hV : ∀ i, |(v i:ℝ)| ≤ slowness I * σ^2)
    (hm : loss (drift p) u ≤ α₀/(4*σ^d₁)) :
    α₀/(2*σ^d₁) ≤ massAt δ (drift p) u (project g v) := by
  have h₁ := floor_pos I
  have h₂ := slow_pos I
  have h₀ := zero_lt_one.trans_le hs
  have he := compare_mean g hr hu hl hs hL ht ht' hv (by positivity) hV
  have ha : (Real.exp (-1)/(16*σ))^d₁ = α₀/σ^d₁ := by
    rw [floorMass,← div_pow,div_div]
  have hb : 2*(slowness I * σ^2)/σ^2 * (8/σ)^d₁ = α₀/(4*σ^d₁) := by
    rw [slowness,div_pow]
    field_simp
    ring
  rw [ha,hb] at he
  rw [mul_comm (4:ℝ) (σ^d₁),← div_div] at he hm
  rw [mul_comm (2:ℝ) (σ^d₁),← div_div]
  linarith only [he,hm]

end AH.Census.Group.Heat.Motion
