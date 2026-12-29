module

public import Pairing.SeasonZone
public import Pairing.PatrolCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Turning the width fraction into a density constraint -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic.Atlas
open Function QXY.Ray Veil Swarm Sweep.Beacon Census.Group.Heat Census.Group.Heat.Motion Census.Group Records Sweep Thinning Filter Topology

variable {I : Type} [Fintype I] {K₃ ν v H p q b₄ σ ξ η t U μ β : ℝ}
    {r w m a' A' K q' W' Z₁ m' N : ℕ} {i : I}
local notation "𝕋" => (Protocol I K₃ v b₄ q p H r)
local notation "𝕋₅" => (Season I K₃ v b₄ q p H r ν m w σ a' A')

variable {D₈ : ℝ} {u₈ : ℕ}
local notation "𝑊₀" => scanFactor I (bandPrice K₃) (physicalFactor K₃)
local notation "𝑊₁" => (𝑊₀*Census.Group.Heat.Motion.fill I m/(w:ℝ)^2)
local notation "𝑊₂" => (𝑊₁*σ^2 ≤ limitDensity I*Census.Group.Heat.Motion.fill I m)
local notation "𝑊₃" => (v ≤ relativeWidth I K₃)

theorem Season.width_price (h : 𝕋₅) (hv : 𝑊₃) : 0 < 𝑊₁ ∧ 𝑊₂ := by
  have hw := zero_lt_one.trans_le (h.large.trans h.small)
  have hf := zero_lt_one.trans_le (fill_one (I := I) h.coupled.unit)
  have hb := scanFactor_pos I (bandPrice K₃) h.coupled.factor
  have hx := h.plan.pos
  have hh : v^2 ≤ limitDensity I / 𝑊₀ :=
    (show v^2 ≤ v by rw [pow_two]; exact mul_le_of_le_one_right hx.le (hv.trans (relative_le I K₃))).trans (hv.trans (min_le_right ..))
  refine ⟨by positivity,?_⟩
  rw [h.span,mul_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh
    (sq_nonneg (w:ℝ))) (by positivity : 0 ≤ 𝑊₁)).trans_eq ?_
  field_simp

end AH.Mosaic.Atlas
