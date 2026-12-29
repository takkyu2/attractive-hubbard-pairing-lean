module

public import Pairing.ThinSize
public import Pairing.HitchTurn
public import Pairing.FuelBand
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Stock pays the displacement allowance before choosing the relative observation width -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Thinning
open Function QXY.Ray Veil

variable {I C Ω J : Type} [Fintype I] {μ : Mean Ω} {p q a b M H T D κ : ℝ}
  {r N : ℕ} {d : C → C → ℕ} {S : Finset J}
variable (hp : Allowed p)

open Census.Group.Heat.Motion
variable {K ν v π ε : ℝ} {m w : ℕ}
local notation "w₄" => (4*(4*cell K ν):ℕ)
local notation "a₄" => ((w₄:ℕ):ℝ)
local notation "d₄" => Fintype.card I
local notation "ρ₄" => baseDensity I K ν
local notation "𝑛₄" => pool I K ν
local notation "𝑙₄" => (⌈𝑛₄⌉₊)
local notation "𝑓₄" => fill I m
local notation "𝑡₄" => (d₄ = 2 ∨ d₄ = 3)

variable (hc : Coupled K ν v m)
include hc

theorem allowance_density : 𝑓₄*(2*10^20) ≤ ρ₄*a₄^2 := by
  have hv := hc.cold.radius
  have h₀ := hc.log_bounds.1
  have h₁ : 0 < logCell K ν := by linarith only [h₀,hc.large]
  unfold baseDensity fill
  split
  · unfold target
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hv h₁.le,h₀,h₁]
  push_cast
  linarith only [hv]

theorem allowance_stock : 1*𝑓₄*a₄^d₄ ≤ (𝑙₄:ℝ)*a₄^2 := by
  have hw := hc.scale
  have h₀ := (hc.density I).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (sq_nonneg _))
  rw [one_mul,pool,div_mul_eq_mul_div,le_div_iff₀ (by norm_num),mul_pow]
  calc
    _ = 𝑓₄*(2*10^20)*a₄^d₄ := by ring
    _ ≤ (ρ₄*a₄^2)*(4^d₄*a₄^d₄) := by
      exact mul_le_mul (allowance_density hc) (le_mul_of_one_le_left (by positivity)
        (one_le_pow₀ (by norm_num))) (by positivity) (by positivity)
    _ = _ := by ring

theorem allowance_cap (hd : 𝑡₄) : (𝑙₄:ℝ) ≤ occupancyCap I K ν := by
  rw [cap_eq]
  have hp : 1 ≤ 𝑛₄ := (hc.unit.trans hc.log_bounds.1).trans (pool_lower hc.cold hd)
  linarith only [hp,Nat.ceil_lt_add_one (show 0 ≤ 𝑛₄ by linarith only [hp])]

end AH.Thinning
