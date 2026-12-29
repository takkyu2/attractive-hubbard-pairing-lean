module

public import Pairing.HitchChoose
public import Pairing.StrongClose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Separating pairs and fixed sites in a physical cubic ball -/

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

variable {p s π : ℝ}
local notation "v₉" => Real.exp (m:ℝ)
local notation "u₉" => Real.exp (-(m:ℝ))

theorem Broad.cubic_park (h : Broad I m σ D) (hd : d₁ = 3)
    (hc : 0 ≤ c) (hb : 0 ≤ π)
    (hc' : c*E^2*29^3*x₀^((k+2)+30) ≤ v₉)
    (hs' : p*s ≤ c*x₀^k*σ₀) (hb' : π*σ^2 ≤ E*x₀) :
    p*(N₈:ℝ)*(s*π^2) ≤ u₉ := by
  rw [show p*(N₈:ℝ)*(s*π^2) = (N₈:ℝ)*(p*s*π^2) by ring]
  apply h.cubic_close hd (by positivity) hc'
  have ht := h.window.positive
  rw [show p*s*π^2*σ^4 = p*s*(π*σ^2)^2 by ring]
  exact (mul_le_mul hs' (pow_le_pow_left₀ (by positivity) hb' _) (by positivity)
    (by positivity)).trans_eq (by rw [pow_add]; ring)

theorem Broad.cubic_fixed (h : Broad I m σ D) (hd : d₁ = 3)
    (hc : 0 ≤ c) (he : 0 ≤ E) (hp : 0 ≤ p) (hs : 0 ≤ s)
    (hc' : c*E*29^3*x₀^((k+1)+30) ≤ v₉)
    (hs' : p*s ≤ c*x₀^k) (hb' : π*σ^2 ≤ E*x₀) :
    p*(N₈:ℝ)*(s*π) ≤ u₉ := by
  rw [show p*(N₈:ℝ)*(s*π) = (N₈:ℝ)*(p*s*π) by ring]
  apply h.cubic_close hd (by positivity) hc'
  have ht := h.window.positive
  rw [show p*s*π*σ^4 = p*s*(π*σ^2)*σ^2 by ring]
  have h₀ := (mul_le_mul_of_nonneg_left hb' (mul_nonneg hp hs)).trans
    (mul_le_mul_of_nonneg_right hs' (by positivity))
  exact (mul_le_mul h₀ (pow_le_pow_right₀ h.window.big (show 2 ≤ d₁ by omega))
    (sq_nonneg _) (by positivity)).trans_eq (by rw [pow_add]; ring)

end AH.Census.Group.Heat.Motion
