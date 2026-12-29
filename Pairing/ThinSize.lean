module

public import Pairing.ThinLaw
public import Pairing.FuelLimit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Half the physical lower stock of a counting box dominates any fixed thinning threshold -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Thinning
open Function QXY.Ray Veil

variable {I C Ω J : Type} [Fintype I] {μ : Mean Ω} {p q a b M H T D κ : ℝ}
  {r N : ℕ} {d : C → C → ℕ} {S : Finset J}
variable (hp : Allowed p)

open Census.Group.Heat.Motion
variable {K ν : ℝ}
local notation "s₄" => (cell K ν:ℝ)
local notation "w₄" => (4*(4*cell K ν):ℕ)
local notation "d₄" => Fintype.card I
local notation "ρ₄" => baseDensity I K ν

def pool (I : Type) [Fintype I] (K ν : ℝ) :=
  baseDensity I K ν * (4*((4*(4*cell K ν):ℕ):ℝ))^Fintype.card I / (2*10^20)

theorem pool_eq : 2 * pool I K ν = ρ₄ * (4*(w₄:ℝ))^d₄ / 10^20 := by
  unfold pool
  ring

theorem cap_eq : occupancyCap I K ν = (2*10^32)*pool I K ν := by
  unfold occupancyCap pool
  ring

theorem pool_slack (h : Swarm.Small K ν) (hd : d₄ = 2 ∨ d₄ = 3) :
    10^20 * logCell K ν ≤ pool I K ν := by
  have hs : 0 < s₄ := by linarith only [cell_four h.hk h.pos h.one]
  have hl : 0 ≤ logCell K ν := zero_le_one.trans (one_le_logCell h.hk h.pos h.one)
  unfold pool baseDensity
  rcases hd with h₂|h₃
  · rw [ite_eq_left h₂,h₂,target]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right h.radius hl,hl]
  rw [ite_eq_right (show d₄ ≠ 2 by omega),h₃]
  have ht : logCell K ν ≤ s₄ := (Real.log_le_sub_one_of_pos hs).trans (by linarith)
  push_cast
  linarith only [mul_le_mul_of_nonneg_right h.radius hs.le,ht,hs]

theorem pool_lower (h : Swarm.Small K ν) (hd : d₄ = 2 ∨ d₄ = 3) :
    logCell K ν ≤ pool I K ν := by
  linarith only [pool_slack h hd,one_le_logCell h.hk h.pos h.one]

theorem pool_range (hk : 10^25 ≤ K) (H : ℝ) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν, 0 < ν → ν ≤ ν₀ → Swarm.Small K ν ∧
      ∀ (I : Type) [Fintype I], Fintype.card I = 2 ∨ Fintype.card I = 3 →
        4*H ≤ pool I K ν := by
  obtain ⟨ν₀,hν,hq⟩ := beyond_cell hk (16*Real.exp (4*H))
  refine ⟨ν₀,hν,fun ν h₁ h₂ => ?_⟩
  obtain ⟨hh,he⟩ := hq ν h₁ h₂
  refine ⟨hh,fun I _ hi => le_trans ?_ (pool_lower hh hi)⟩
  have hp := cell_four hh.hk hh.pos hh.one
  unfold logCell
  rw [Real.le_log_iff_exp_le (by linarith only [hp])]
  push_cast at he
  linarith only [he]

end AH.Thinning
