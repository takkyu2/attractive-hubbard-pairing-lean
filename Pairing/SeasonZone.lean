module

public import Pairing.Season
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform large-scale choices with a reserve for both density readings -/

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

structure Season (I : Type) [Fintype I] (K v b q p H : ℝ) (r : ℕ) (ν : ℝ) (m w : ℕ)
    (σ : ℝ) (a A : ℕ) : Prop where
  plan : Protocol I K v b q p H r
  coupled : Coupled K ν v m
  width : w = 4*(4*cell K ν)
  span : σ = v*w
  scale : a = Trio.spanUnits σ
  block : A = Trio.blockUnits w σ
  large : 1 ≤ σ
  small : σ ≤ w
  close : b*σ + b*σ ≤ (4*w:ℕ)
  supply : 4*H ≤ pool I K ν
  regime : Regime m w r A ν (tighten (tighten (tighten (tighten p))))
  reserve : 16*Atlas.reserve 1 (r+1) ≤ (tighten (tighten p))^(r+1+1)*(cell K ν:ℝ)

theorem Protocol.zone (h : 𝕋) :
    ∀ᶠ m in atTop, ∀ ν, (Coupled K₃ ν v m) →
      Season I K₃ v b₄ q p H r ν m (4*(4*cell K₃ ν):ℕ) (v*((4*(4*cell K₃ ν):ℕ):ℝ)) (Trio.spanUnits (v*((4*(4*cell K₃ ν):ℕ):ℝ))) (Trio.blockUnits (4*(4*cell K₃ ν):ℕ) (v*((4*(4*cell K₃ ν):ℕ):ℝ))) := by
  have hp := h.price
  have hp₂ : 0 < 𝕋₁ := by unfold tighten; positivity
  have hp₄ : 0 < 𝕋₂ := by unfold tighten; positivity
  filter_upwards [eventual_regime K₃ v r hp₄ h.share,nat_event (4*H),
    nat_event (16*reserve 1 (r+1)/𝕋₁^(r+1+1))] with j hz hh hr y hc
  have hs := hc.log_bounds.1
  have ht := hc.scale
  refine ⟨h,hc,rfl,rfl,rfl,rfl,hc.window.big,
    mul_le_of_le_one_left ht.le (by linarith only [h.share]),?_,
    (hh.trans hs).trans (pool_lower hc.cold h.dim),hz y hc,?_⟩
  · push_cast
    have hx := mul_le_mul_of_nonneg_right h.width ht.le
    push_cast at hx
    linarith only [hx]
  have hv : 0 < (cell K₃ y:ℝ) := by
    linarith only [cell_four hc.cold.hk hc.cold.pos hc.cold.one]
  rw [mul_comm (𝕋₁^_)]
  apply (div_le_iff₀ (by positivity)).mp
  exact ((hr.trans hs).trans (Real.log_le_sub_one_of_pos hv)).trans
    (sub_le_self _ zero_le_one)

end AH.Mosaic.Atlas
