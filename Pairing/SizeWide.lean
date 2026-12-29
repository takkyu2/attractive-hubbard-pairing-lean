module

public import Pairing.SizePoint
public import Pairing.SizeRoom
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A growing cap for intersections with both fleets -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Spectral Filter Topology

variable {I B : Type} [Fintype I] {m n L : ℕ} {A : Gauge}
  {M σ a q R D H η E F G c ε t T x w : ℝ} {ξ : I → ℤ}
local notation "d₁" => Fintype.card I
variable [Fintype B] {u : B → ℝ} {d : B → ℕ}
local notation "x₀" => (m:ℝ)
local notation "σ₀" => σ^d₁

local notation "w₇" => runway I m σ
local notation "R₇" => ((m:ℝ)^2 * w₇)

variable {j k : ℕ}

local notation "k₈" => gapRadius I m σ
local notation "v₈" => loadScale I m σ
local notation "b₈" => (2*k₈+1:ℕ)
local notation "N₈" => (b₈^d₁:ℕ)

variable (h : Broad I m σ D)
include h

theorem Broad.wide_load (hd : d₁ = 2 ∨ d₁ = 3) (hl : x₀^35 ≤ σ) :
    x₀^5*v₈*R₇^d₁ ≤ σ₀ := by
  have hs := h.window.positive
  rcases hd with hd|hd
  · rw [loadScale,ite_eq_left hd,hd]
    have hr : x₀^3*R₇ ≤ σ := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.unit (by decide : (3:ℕ) ≤ 6))
        (by have := h.pos; positivity : 0 ≤ R₇)).trans h.radius
    rw [show x₀^5*x₀*R₇^2 = (x₀^3*R₇)^2 by ring]
    exact pow_le_pow_left₀ (by have := h.pos; positivity) hr _
  rw [loadScale,ite_eq_right (show ¬d₁ = 2 by omega),hd,runway,ite_eq_right (by omega)]
  have hx := (pow_le_pow_right₀ h.unit (by decide : (5:ℕ) ≤ 35)).trans hl
  have ht := (pow_le_pow_right₀ h.unit (by decide : (30:ℕ) ≤ 35)).trans hl
  rw [show x₀^5*σ*(x₀^2*x₀^8)^3 = (x₀^5*σ)*x₀^30 by ring]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hx hs.le) ht (by positivity)
    (by positivity)).trans_eq (by ring)

theorem Broad.wide_room (hd : d₁ = 2 ∨ d₁ = 3) (hl : x₀^35 ≤ σ)
    (hc : 0 ≤ c) (hε : 0 ≤ ε) (hsmall : c*29^3 ≤ ε*x₀^5) :
    c*v₈*(N₈:ℝ) ≤ ε*σ₀ := by
  have hv : 0 ≤ v₈ := by unfold loadScale; split; positivity; exact h.window.positive.le
  have hm : 0 ≤ R₇ := by have := h.pos; positivity
  rw [Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (h.gap (by omega)) d₁) (by positivity : 0 ≤ c*v₈)).trans ?_
  rw [mul_pow,show c*v₈*((29:ℝ)^d₁*R₇^d₁) = (c*29^d₁)*(v₈*R₇^d₁) by ring]
  have hh := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 29)
    (show d₁ ≤ 3 by omega)) hc).trans hsmall
  apply (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ v₈*R₇^d₁)).trans
  rw [mul_assoc ε,← mul_assoc (x₀^5)]
  exact mul_le_mul_of_nonneg_left (h.wide_load hd hl) hε

omit h in
theorem roomy_growing (hd : d₁ = 2 ∨ d₁ = 3) (hD : 0 ≤ D)
    (hH : leak I H ≤ floorMass I/8) (hε : 0 < ε) (k : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ σ, zone m σ → Roomy I k m σ D H ε ((m:ℝ)^4) := by
  have hs : 0 < min (1/2) ε := lt_min (by norm_num) hε
  filter_upwards [prepare_scale hd hD hH hε k,pow_event 1 35,
    nat_event (29^3/(min (1/2) ε))] with j hj hl hsmall
  intro y hy
  have hh := hj y hy
  rw [one_mul] at hl
  rw [div_le_iff₀ hs,mul_comm (j:ℝ)] at hsmall
  refine ⟨hh,fun n hn => ?_⟩
  rw [Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _)).trans
    (hh.broad.wide_room hd (hl.trans hy.lower) (by positivity) hs.le ?_)
  exact (mul_le_mul_of_nonneg_left hsmall (show (0:ℝ) ≤ (j:ℝ)^4 by positivity)).trans_eq
    (by ring)

end AH.Census.Group.Heat.Motion
