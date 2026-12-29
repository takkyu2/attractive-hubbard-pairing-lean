module

public import Pairing.SeasonZone
public import Pairing.SizeWide
public import Pairing.MosaicVolume
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Fitting both physical central occupancies into the growing midpoint allowance -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic.Atlas
open Function QXY.Ray Veil Swarm Sweep.Beacon Census.Group.Heat Census.Group.Heat.Motion Census.Group Records Sweep Thinning Filter Topology

variable {I : Type} [Fintype I] {K₃ ν v H p q b₄ σ ξ η t U μ β : ℝ}
    {r w m a' A' K q' W' Z₁ m' N : ℕ} {i : I}
local notation "𝕋" => (Protocol I K₃ v b₄ q p H r)
local notation "𝕋₅" => (Season I K₃ v b₄ q p H r ν m w σ a' A')

local notation "𝘭₀" => (m:ℝ)
local notation "𝘭₁" => (loadScale I m σ)
local notation "𝘭₂" => (occupancyCap I K₃ ν)
local notation "𝘭₃" => (physicalFactor K₃)
local notation "𝘭₄" => (bulk 1 (r+1))
local notation "𝘭₅" => (64*𝘭₃/v)
local notation "𝘭₆" => (2*𝘭₄*𝘭₅+2 ≤ 𝘭₀)
local notation "𝘭₇" => (𝘭₄*𝘭₀^2*𝘭₂)
local notation "𝘭₈" => (𝘭₀^4*𝘭₁)

theorem Season.cap_load (h : 𝕋₅) : 𝘭₂ ≤ 𝘭₅*𝘭₁ := by
  have ht := (h.coupled.capped I).2
  have hw := h.width
  rw [← hw] at ht
  have hs : 0 < (w:ℝ) := by rw [hw]; exact h.coupled.scale
  have hp := h.plan.pos
  have h₀ : 0 ≤ 𝘭₃ := by unfold physicalFactor; positivity
  refine ht.trans ?_
  rw [loadScale,Motion.fill,h.span]
  rcases h.plan.dim with hd|hd
  · rw [ite_eq_left hd,ite_eq_left hd,hd]
    field_simp
    have hy := mul_le_mul_of_nonneg_left h.plan.share (show 0 ≤ 𝘭₃*𝘭₀ by positivity)
    linarith only [hy,show 0 ≤ 𝘭₃*𝘭₀ by positivity]
  rw [ite_eq_right (by omega),ite_eq_right (by omega),hd]
  exact le_of_eq (by field_simp; ring)

theorem Season.both_load (h : 𝕋₅) (hn : 𝘭₆) : 2*𝘭₇+2 ≤ 𝘭₈ ∧ 2 ≤ 𝘭₈ := by
  have hy : 1 ≤ 𝘭₁ := by
    unfold loadScale
    split
    · linarith only [h.coupled.large]
    exact h.large
  have hm : 1 ≤ 𝘭₀ := by linarith only [h.coupled.large]
  have hh : 0 ≤ 𝘭₄ := by unfold bulk; positivity
  have hu := (one_le_pow₀ hm (n := 2)).trans (le_mul_of_one_le_right
    (sq_nonneg 𝘭₀) hy)
  have hz : 0 ≤ 𝘭₀^2*𝘭₁ := by linarith only [hu]
  have hv := mul_le_mul_of_nonneg_left h.cap_load (show 0 ≤ 2*𝘭₄*𝘭₀^2 by positivity)
  have ht := mul_le_mul_of_nonneg_right hn hz
  have hr := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm (show 3 ≤ 4 by decide))
    (show 0 ≤ 𝘭₁ by linarith only [hy])
  have he : 2*𝘭₇+2 ≤ 𝘭₈ := by linarith only [hv,ht,hr,hu]
  have := (h.coupled.capped I).1
  exact ⟨he,(le_add_of_nonneg_left (by positivity)).trans he⟩

end AH.Mosaic.Atlas
