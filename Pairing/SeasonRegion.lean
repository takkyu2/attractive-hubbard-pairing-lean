module

public import Pairing.SeasonWidth
public import Pairing.SeasonDetect
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Summing over a fixed observation region and external target set -/

@[expose] public section
noncomputable section
open Classical Finset
open AH.Sweep.Panel.Collection
namespace AH.Mosaic.Atlas
open Function QXY.Ray Veil Swarm Sweep.Beacon Census.Group.Heat Census.Group.Heat.Motion Census.Group Records Sweep Thinning Filter Topology

variable {I : Type} [Fintype I] {K₃ ν v H p q b₄ σ ξ η t U μ β : ℝ}
    {r w m a' A' K q' W' Z₁ m' N : ℕ} {i : I}
local notation "d₄" => Fintype.card I
local notation "𝕋" => (Protocol I K₃ v b₄ q p H r)
local notation "𝕋₅" => (Season I K₃ v b₄ q p H r ν m w σ a' A')

variable {D₈ : ℝ} {u₈ : ℕ}
local notation "𝑊₀" => scanFactor I (bandPrice K₃) (physicalFactor K₃)
local notation "𝑊₁" => (𝑊₀*Census.Group.Heat.Motion.fill I m/(w:ℝ)^2)
local notation "𝑊₃" => (v ≤ relativeWidth I K₃)
local notation "𝑊₆" => (watchCost I m)
local notation "𝑊₇" => (gapRadius I m σ)
local notation "𝑊₈" => (CheckKind.cost d₄)
local notation "𝑊₉" => (1*(2*r+1)^4*(2*(4*w))^d₄:ℕ)

def watchRegion (I : Type) [Fintype I] (v : ℝ) (r : ℕ) :=
  (2*(r:ℝ)+1)^4*(8/v)^Fintype.card I*Real.exp 1

local notation "𝑊₄" => (watchRegion I v r)
local notation "𝑊₅" => (Patrol I m σ D₈ 𝑊₄ (u₈*Real.exp 1))

theorem Protocol.patrol (h : 𝕋) (D₈ : ℝ) (u₈ : ℕ) :
    ∀ᶠ m in atTop, ∀ σ, Motion.zone m σ → Patrol I m σ D₈ 𝑊₄ (u₈*Real.exp 1) := by
  have := h.pos
  exact patrol_zone h.dim (by unfold watchRegion; positivity) (by positivity) D₈

theorem Season.count_price (h : 𝕋₅) {j : ℕ} (hj : j ≤ 𝑊₉) :
    j*Real.exp 1 ≤ 𝑊₄*σ^d₄ := by
  have hv := h.plan.pos
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj : (j:ℝ) ≤ (𝑊₉:ℝ))
    (Real.exp_pos _).le).trans_eq ?_
  rw [watchRegion,h.span,mul_right_comm _ (Real.exp 1),mul_assoc _ ((8/v)^d₄),← mul_pow]
  rw [show 8/v*(v*w) = 8*w by field_simp]
  push_cast
  ring

theorem Season.pair_price (h : 𝕋₅) (hv : 𝑊₃) (ht : 𝑊₅) {j : ℕ} (hj : j ≤ 𝑊₉) :
    𝑊₈ j (Real.exp 1) 𝑊₁ (.pair 𝑊₇) ≤ 𝑊₆ := by
  obtain ⟨hp,hb⟩ := h.width_price hv
  rw [CheckKind.cost,Nat.cast_mul]
  exact ht.near hp.le hb (h.count_price hj)

theorem Season.probe_price (h : 𝕋₅) (hv : 𝑊₃) (ht : 𝑊₅) {j : ℕ} (hj : j ≤ u₈) :
    𝑊₈ j (Real.exp 1) 𝑊₁ (.probe 𝑊₇) ≤ 𝑊₆ := by
  rw [CheckKind.cost,Nat.cast_mul]
  exact ht.target (Nat.cast_nonneg _) (Real.exp_pos _).le (h.width_price hv).2
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (Real.exp_pos _).le)

end AH.Mosaic.Atlas
