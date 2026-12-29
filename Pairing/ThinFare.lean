module

public import Pairing.ThinAllowance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Quantitative price of failing the two short-trip tests at the arrival end -/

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
local notation "𝑛₄" => pool I K ν
local notation "𝑙₄" => (⌈𝑛₄⌉₊)
local notation "𝑓₄" => fill I m
local notation "𝑐₄" => physicalFactor K
local notation "𝑏₄" => bandPrice K
local notation "𝐸₄" => scanFactor I 𝑏₄ 𝑐₄
local notation "𝑡₄" => (d₄ = 2 ∨ d₄ = 3)

local notation "𝑗₄" => (𝐸₄*𝑓₄/a₄^2)
local notation "𝑄₄" => (512*Real.exp 1*𝐸₄*fare I b ≤ 1/2)
local notation "𝑊₄" => (Real.exp 1 * Real.exp (-(𝑙₄:ℝ)/2))

theorem travel_radius (I : Type) [Fintype I] (K : ℝ) :
    ∃ b, 1 ≤ b ∧ 512*Real.exp 1*scanFactor I (bandPrice K) (physicalFactor K)*fare I b ≤ 1/2 :=
  low_fare I 512 _ one_pos

variable (hc : Coupled K ν v m)
include hc

theorem fare_per_point (h : 𝑄₄) (hp : p ≤ 512*a₄^d₄) :
    p*(Real.exp 1*(𝑗₄*fare I b)) ≤ (𝑙₄:ℝ)/2 := by
  have he : 0 < 𝐸₄ := scanFactor_pos _ _ hc.factor
  have hf : 0 < 𝑓₄ := zero_lt_one.trans_le (fill_one hc.unit)
  have hw := hc.scale
  exact fare_bound hc.unit hw (by norm_num) h hp (by positivity)
    (div_mul_cancel₀ _ (by positivity : a₄^2 ≠ 0)).le (allowance_stock hc)

theorem suppression (hd : 𝑡₄) : 2*3*𝑊₄ ≤ 4*Real.exp (-(m:ℝ)) := by
  have hp : 10^20*(m:ℝ) ≤ (𝑙₄:ℝ) :=
    (mul_le_mul_of_nonneg_left hc.log_bounds.1 (by norm_num : 0 ≤ (10:ℝ)^20)).trans
      ((pool_slack hc.cold hd).trans (Nat.le_ceil _))
  have he : 1 + -(𝑙₄:ℝ)/2 ≤ -(m:ℝ)-1 := by linarith only [hp,hc.large]
  rw [← Real.exp_add]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by norm_num : 0 ≤ (2:ℝ)*3)).trans ?_
  rw [Real.exp_sub,← mul_div_assoc,div_le_iff₀ (Real.exp_pos _),mul_right_comm (4:ℝ)]
  exact mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp 1])
    (Real.exp_pos _).le

end AH.Thinning
