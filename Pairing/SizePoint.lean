module

public import Pairing.SizeSpec
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Small excluded volume at planar logarithmic and cubic linear filling -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat.Motion
open Records Sweep Spectral Filter Topology

variable {I B : Type} [Fintype I] {m n L : ℕ} {A : Gauge}
  {M σ a q R D H η E F G c ε t T x w : ℝ} {ξ : I → ℤ}
local notation "d₁" => Fintype.card I
local notation "d₀" => (Fintype.card I:ℝ)
variable [Fintype B] {u : B → ℝ} {d : B → ℕ}
local notation "x₀" => (m:ℝ)
local notation "σ₀" => σ^d₁

local notation "w₇" => runway I m σ
local notation "R₇" => ((m:ℝ)^2 * w₇)

variable {j k : ℕ}

def gapRadius (I : Type) [Fintype I] (m : ℕ) (σ : ℝ) :=
  ⌈4*(Fintype.card I:ℝ)*((m:ℝ)^2*runway I m σ)+1⌉₊

def loadScale (I : Type) [Fintype I] (m : ℕ) (σ : ℝ) : ℝ :=
  if Fintype.card I = 2 then m else σ

local notation "k₈" => gapRadius I m σ
local notation "v₈" => loadScale I m σ
local notation "b₈" => (2*k₈+1:ℕ)
local notation "N₈" => (b₈^d₁:ℕ)

theorem gap_ge : 4*d₀*R₇+1 ≤ (k₈:ℝ) := Nat.le_ceil _

variable (h : Broad I m σ D)
include h

theorem Broad.gap (hd : d₁ ≤ 3) : ((b₈:ℕ):ℝ) ≤ 29*R₇ := by
  have hg : (k₈:ℝ) < 4*d₀*R₇+1+1 :=
    Nat.ceil_lt_add_one (by have := h.pos; positivity)
  have hr := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h.unit (n := 2))
    (show 1 ≤ w₇ by linarith only [h.low])
  have hd' : d₀ ≤ 3 := by exact_mod_cast hd
  push_cast
  linarith only [hg,hr,mul_le_mul_of_nonneg_right hd' (zero_le_one.trans hr)]

theorem Broad.loaded (hd : d₁ = 2 ∨ d₁ = 3) (hl : x₀^30 ≤ σ) :
    x₀*v₈*R₇^d₁ ≤ σ₀ := by
  have hs := h.window.positive
  rcases hd with hd|hd
  · rw [loadScale,ite_eq_left hd,hd]
    have hr : x₀*R₇ ≤ σ := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (le_self_pow₀ h.unit (by norm_num : (6:ℕ) ≠ 0))
        (by have := h.pos; positivity : 0 ≤ R₇)).trans h.radius
    rw [← sq,← mul_pow]
    exact pow_le_pow_left₀ (by have := h.pos; positivity) hr _
  rw [loadScale,ite_eq_right (show ¬d₁ = 2 by omega),hd,runway,ite_eq_right (by omega)]
  have hx := (le_self_pow₀ h.unit (by norm_num : (30:ℕ) ≠ 0)).trans hl
  rw [show x₀*σ*(x₀^2*x₀^8)^3 = (x₀*σ)*x₀^30 by ring]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hx hs.le) hl (by positivity)
    (by positivity)).trans_eq (by ring)

theorem Broad.room (hd : d₁ = 2 ∨ d₁ = 3) (hl : x₀^30 ≤ σ)
    (hc : 0 ≤ c) (hε : 0 ≤ ε) (hsmall : c*29^3 ≤ ε*x₀) :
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
  rw [mul_assoc ε,← mul_assoc x₀]
  exact mul_le_mul_of_nonneg_left (h.loaded hd hl) hε

end AH.Census.Group.Heat.Motion
