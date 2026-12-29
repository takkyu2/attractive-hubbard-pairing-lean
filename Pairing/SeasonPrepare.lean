module

public import Pairing.SeasonZone
public import Pairing.MosaicGrant
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A dilute window and arbitrarily fine internal clocks, including the readout delay -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic.Atlas
open Function QXY.Ray Veil Swarm Sweep.Beacon Census.Group.Heat Census.Group.Heat.Motion Census.Group Records Sweep Thinning Filter Topology

variable {I : Type} [Fintype I] {K₃ ν v H p q b₄ σ ξ η t U μ β : ℝ}
    {r w m a' A' K q' W' Z₁ m' N : ℕ} {i : I}
local notation "d₄" => Fintype.card I
local notation "𝕋" => (Protocol I K₃ v b₄ q p H r)
local notation "𝕋₁" => (tighten (tighten p))
local notation "𝕋₂" => (tighten (tighten 𝕋₁))
local notation "𝕋₅" => (Season I K₃ v b₄ q p H r ν m w σ a' A')
local notation "𝕋₈" => (baseDensity I K₃ ν)
local notation "𝕋₉" => (Census.Face.readDelay (d₄:ℝ) (𝕋₈/10^20))

local notation "B₉" => (r+pad m+1+1)
local notation "𝒌₀" => (Trio.runLength A' + 1)
local notation "𝒌₁" => (budget d₄ w B₉)
local notation "𝒌₂" => (rimMax d₄ 𝒌₁ 𝒌₀)
local notation "𝒌₃" => (widthBound d₄ w (r+pad m+1) + 𝒌₀)
local notation "𝒌₄" => (targetPrice 𝕋₂ B₉)

theorem Protocol.dilute (h : 𝕋) {P : ℕ → ℝ → Prop}
    (hP : ∀ᶠ j in atTop, ∀ y, Census.Group.Heat.Motion.zone j y → P j y) :
    ∀ᶠ z in 𝓝[>] (0:ℝ), ∃ j w' s a A, Season I K₃ v b₄ q p H r z j w' s a A ∧ P j s := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h.zone
  have hp := (eventually_ge_atTop N).and hP
  obtain ⟨x,hx,hh⟩ := physical_windows (P := fun j y => N ≤ j ∧ P j y) h.scale h.pos
    (hp.mono fun j hj y hy => ⟨hj.1,hj.2 y hy⟩)
  filter_upwards [eventually_mem_nhdsWithin (s := Set.Ioi (0:ℝ)) (a := 0),
    nhdsWithin_le_nhds (ge_mem_nhds hx)] with z hz hz'
  obtain ⟨j,hj,hl,he⟩ := hh z hz hz'
  exact ⟨j,_,_,_,_,hN j hl z hj,he⟩

theorem Season.prepare (h : 𝕋₅) (i : I) (N : ℕ) :
    ∀ᶠ K in atTop, ∃ q' W', Trio.Sizes A' K q' W' ∧ N ≤ q' ∧
      (4/3)/(q':ℝ) ≤ 𝕋₉ ∧
      ∀ᶠ η in 𝓝[>] (0:ℝ), ∃ ξ : ℝ, 0 < ξ ∧
        Trio.Offer i A' K q' W' 𝒌₁ 𝒌₂ 300 𝒌₃ 𝒌₄ η 256 ξ := by
  have hd : 0 < 𝕋₉ := Census.Face.delay_pos (by positivity) _
  have hn := nat_event ((4/3)/𝕋₉)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hn
  filter_upwards [h.regime.prepare i (max (max N M) 1)] with k hk
  obtain ⟨a,b,hs,ha,hq⟩ := hk
  have he := hM a (by omega)
  have hu : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
  refine ⟨a,b,hs,by omega,(div_le_iff₀ hu).mpr ?_,hq⟩
  rw [mul_comm]
  exact (div_le_iff₀ hd).mp he

end AH.Mosaic.Atlas
