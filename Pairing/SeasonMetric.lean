module

public import Pairing.SeasonReview
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform tests pay for all three faces simultaneously -/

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

variable {D₈ : ℝ} {u₈ : ℕ}
local notation "𝑊₆" => (watchCost I m)

variable {C Ω : Type} {d : C → C → ℕ} {ξ₈ : Mean Ω} {Q : Ω → C → Prop}
    {a₈ : ℝ} {Y : Ω → Finset C}
local notation "𝑑₉" => (watchMetric I d)
local notation "𝑊ₑ" => (Review I m σ D₈ K₃ v r u₈ p)
local notation "𝑊ₒ" => (2*3*𝑊₆)
local notation "𝑊ₚ" => (r+pad m+1+1)

theorem Review.small (h : 𝑊ₑ) :
    Real.exp (-(m:ℝ)) ≤ 𝑊₆ := by
  rw [watchCost]
  split
  · exact Real.exp_le_exp.mpr (neg_le_neg (fourth_le h.scale.broad.unit))
  exact le_rfl

theorem Review.test [Fintype C] (h : 𝑊ₑ) (hu : 0 ≤ a₈) (ha : a₈ ≤ 𝑊ₒ)
    (ht : UniformTest ξ₈ d 𝑊ₚ Q a₈) : Rare ξ₈ 𝑑₉ (flaggedSet Q) 𝕋₂ := by
  have hm := h.scale.broad.unit
  have hr := pad_bound hm (r+2)
  rw [show r+2+pad m = r+pad m+1+1 by omega] at hr
  have hp : 0 ≤ 𝕋₂ := by unfold tighten; exact sq_nonneg _
  unfold watchMetric
  unfold watchCost at ha
  split
  next hd =>
    rw [ite_eq_left hd] at ha
    apply h.planar.rare _ hp hu _ ht
    · rw [pow_one]
      exact hr.trans (mul_le_mul_of_nonneg_left
        ((Real.sqrt_le_iff).mpr ⟨by positivity, le_self_pow₀ hm (by decide : (2:ℕ) ≠ 0)⟩)
        (by positivity))
    simpa only [pow_zero,mul_one] using ha
  next hd =>
    rw [ite_eq_right hd] at ha
    apply h.cubic.rare hr hp hu _ ht
    simpa only [pow_zero,mul_one] using ha

end AH.Mosaic.Atlas
