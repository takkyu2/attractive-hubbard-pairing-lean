module

public import Pairing.TwoCost
public import Pairing.FuelBand
public import Pairing.HitchTail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Separation costs at the three observation faces -/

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
local notation "b₈" => (2*k₈+1:ℕ)
local notation "N₈" => (b₈^d₁:ℕ)

local notation "v₉" => Real.exp (fourth m)
local notation "p₉" => (29^3*x₀^30)
local notation "u₉" => Real.exp (-(fourth m))

theorem Broad.sparse (h : Broad I m σ D) (hd : d₁ = 2 ∨ d₁ = 3) :
    (N₈:ℝ)*σ₀*v₉^2 ≤ p₉*σ^4 := by
  have hs := h.window.positive
  have hv := h.pos
  have hg := pow_le_pow_left₀ (Nat.cast_nonneg _) (h.gap (by omega)) d₁
  rw [Nat.cast_pow]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg
    (pow_nonneg hs.le _)) (sq_nonneg _)).trans
  have hx := h.unit
  rcases hd with hd|hd
  · rw [runway,ite_eq_left hd,hd]
    have hf := mul_le_mul_of_nonneg_right
      (mul_le_mul (show (29:ℝ)^2 ≤ 29^3 by norm_num)
        (pow_le_pow_right₀ hx (show 4 ≤ (30:ℕ) by omega)) (by positivity) (by positivity))
      (show 0 ≤ σ^4 by positivity)
    apply le_trans _ hf
    field_simp
    exact le_of_eq (by ring)
  have hu : v₉^2 ≤ σ := by
    rw [← Real.exp_nat_mul,Nat.cast_ofNat]
    exact (Real.exp_le_exp.mpr (by linarith only [fourth_le hx,hx])).trans h.window.1
  rw [runway,ite_eq_right (by omega),hd]
  exact (mul_le_mul_of_nonneg_left hu (by positivity :
    0 ≤ (29*(x₀^2*x₀^8))^3*σ^3)).trans_eq (by ring)

theorem Broad.close (h : Broad I m σ D) (hd : d₁ = 2 ∨ d₁ = 3)
    (hc : 0 ≤ c) (hc' : c*29^3*x₀^(k+30) ≤ v₉)
    (hp : t*(σ^4) ≤ c*x₀^k*σ₀) :
    (N₈:ℝ)*t ≤ u₉ := by
  have hs := h.window.positive
  apply le_of_mul_le_mul_right _ (show 0 < σ^4*v₉^2 by positivity)
  calc
    _ = ((N₈:ℝ)*v₉^2)*(t*σ^4) := by ring
    _ ≤ ((N₈:ℝ)*v₉^2)*(c*x₀^k*σ₀) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = c*x₀^k*((N₈:ℝ)*σ₀*v₉^2) := by ring
    _ ≤ c*x₀^k*(p₉*σ^4) := mul_le_mul_of_nonneg_left (h.sparse hd) (by positivity)
    _ = c*29^3*x₀^(k+30)*σ^4 := by rw [pow_add]; ring
    _ ≤ v₉*σ^4 := mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = _ := by rw [Real.exp_neg]; field_simp

end AH.Census.Group.Heat.Motion
