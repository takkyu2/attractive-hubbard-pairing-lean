module

public import Pairing.HitchClose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # A full exponential in the logarithmic scale for the three-dimensional separation test -/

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

variable {j k : ℕ}

local notation "k₈" => gapRadius I m σ
local notation "b₈" => (2*k₈+1:ℕ)
local notation "N₈" => (b₈^d₁:ℕ)

local notation "v₉" => Real.exp (m:ℝ)
local notation "p₉" => (29^3*x₀^30)
local notation "u₉" => Real.exp (-(m:ℝ))

theorem Broad.cubic_sparse (h : Broad I m σ D) (hd : d₁ = 3) :
    (N₈:ℝ)*σ₀*v₉^2 ≤ p₉*σ^4 := by
  have hs := h.window.positive
  have hv := h.pos
  have hg := pow_le_pow_left₀ (Nat.cast_nonneg _) (h.gap (by omega)) d₁
  rw [Nat.cast_pow]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg
    (pow_nonneg hs.le _)) (sq_nonneg _)).trans
  have hx := h.unit
  have hu : v₉^2 ≤ σ := by
    rw [← Real.exp_nat_mul,Nat.cast_ofNat]
    exact (Real.exp_le_exp.mpr (by linarith only [hx])).trans h.window.1
  rw [runway,ite_eq_right (by omega),hd]
  exact (mul_le_mul_of_nonneg_left hu (by positivity :
    0 ≤ (29*(x₀^2*x₀^8))^3*σ^3)).trans_eq (by ring)

theorem Broad.cubic_close (h : Broad I m σ D) (hd : d₁ = 3)
    (hc : 0 ≤ c) (hc' : c*29^3*x₀^(k+30) ≤ v₉)
    (hp : t*(σ^4) ≤ c*x₀^k*σ₀) :
    (N₈:ℝ)*t ≤ u₉ := by
  have hs := h.window.positive
  apply le_of_mul_le_mul_right _ (show 0 < σ^4*v₉^2 by positivity)
  calc
    _ = ((N₈:ℝ)*v₉^2)*(t*σ^4) := by ring
    _ ≤ ((N₈:ℝ)*v₉^2)*(c*x₀^k*σ₀) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = c*x₀^k*((N₈:ℝ)*σ₀*v₉^2) := by ring
    _ ≤ c*x₀^k*(p₉*σ^4) := mul_le_mul_of_nonneg_left (h.cubic_sparse hd) (by positivity)
    _ = c*29^3*x₀^(k+30)*σ^4 := by rw [pow_add]; ring
    _ ≤ v₉*σ^4 := mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = _ := by rw [Real.exp_neg]; field_simp

end AH.Census.Group.Heat.Motion
