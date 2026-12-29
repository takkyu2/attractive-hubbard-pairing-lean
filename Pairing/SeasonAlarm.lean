module

public import Pairing.SeasonMetric
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Paying for the number test out to the whole buffer -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic.Atlas
open Function QXY.Ray Veil Swarm Sweep.Beacon Census.Group.Heat Census.Group.Heat.Motion Census.Group Records Sweep Thinning Filter Topology

variable {I : Type} [Fintype I] {K₃ ν v H p q b₄ σ ξ η t U μ β : ℝ}
    {r w m a' A' K q' W' Z₁ m' N : ℕ} {i : I}
local notation "𝕋" => (Protocol I K₃ v b₄ q p H r)
local notation "𝕋₁" => (tighten (tighten p))
local notation "𝕋₂" => (tighten (tighten 𝕋₁))
local notation "𝕋₆" => (Coupled K₃ ν v m)

variable {D₈ : ℝ} {u₈ : ℕ}

variable {C Ω : Type} {d : C → C → ℕ} {ξ₈ : Mean Ω} {Q : Ω → C → Prop}
    {a₈ : ℝ} {Y : Ω → Finset C}

variable {C₈ : ℝ}
local notation "𝑉₀" => (r+pad m+1)
local notation "𝑉₁" => (16*reserve 1 𝑉₀)
local notation "𝑉₄" => (𝑉₁ ≤ 𝕋₂^(𝑉₀+1)*(cell K₃ ν:ℝ))

def budgetFactor (r : ℕ) : ℝ := 16*(2*(((r+1:ℕ):ℝ)+66))^4*128^3

theorem reserve_outer (hm : 1 ≤ (m:ℝ)) (r : ℕ) :
    16*reserve 1 (r+pad m+1) ≤ budgetFactor r*(m:ℝ)^2 := by
  have he := pad_bound hm (r+1)
  rw [show r+1+pad m = r+pad m+1 by omega] at he
  have hh : 2*((r+pad m+1:ℕ):ℝ)+1 ≤
      2*(((r+1:ℕ):ℝ)+66)*Real.sqrt (m:ℝ) := by linarith only [he]
  unfold reserve budgetFactor
  rw [Nat.cast_one,one_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hh 4) (by positivity : (0:ℝ) ≤ 128^3))
    (by positivity : (0:ℝ) ≤ 16)).trans_eq ?_
  rw [mul_pow _ (Real.sqrt (m:ℝ)), show 4 = 2*2 by rfl,pow_mul (Real.sqrt (m:ℝ)),
    Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

local notation "𝑉₂" => (budgetFactor r)
local notation "𝑉₃" => (PhysicalWindow m 𝑉₂ (((r+1:ℕ):ℝ)+66) 𝕋₂ 2)

theorem reserve_cap (h : 𝕋₆) (he : 𝑉₃) : 𝑉₄ := by
  have hh := he _ (pad_bound h.unit (r+1))
  rw [show r+1+pad m = 𝑉₀ by omega, Real.exp_neg,← div_eq_mul_inv] at hh
  have hs : Real.exp m ≤ (cell K₃ ν:ℝ) := by
    have hx : 0 < (cell K₃ ν:ℝ) := by
      linarith only [cell_four h.cold.hk h.cold.pos h.cold.one]
    exact (Real.le_log_iff_exp_le hx).mp h.log_bounds.1
  exact (reserve_outer h.unit r).trans (((div_le_iff₀ (Real.exp_pos _)).mp hh).trans
    (mul_le_mul_of_nonneg_left hs (pow_nonneg (sq_nonneg _) _)))

end AH.Mosaic.Atlas
