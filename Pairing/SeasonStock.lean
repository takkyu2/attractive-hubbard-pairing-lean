module

public import Pairing.SeasonTime
public import Pairing.FacePhysical
public import Pairing.FuelPhysical
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One hopping threshold for density readouts and arbitrary capped lists in both dimensions -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic.Atlas
open Function QXY.Ray Veil Swarm Sweep.Beacon Census.Group.Heat Census.Group.Heat.Motion Census.Group Records Sweep Thinning Filter Topology

variable {I : Type} [Fintype I] {K₃ ν v H p q b₄ σ ξ η t U μ β : ℝ}
    {r w m a' A' K q' W' Z₁ m' N : ℕ} {i : I}
local notation "𝕋" => (Protocol I K₃ v b₄ q p H r)
local notation "𝕋₅" => (Season I K₃ v b₄ q p H r ν m w σ a' A')

variable {X : Type} [Fintype X] [AddCommGroup X] {δ : I → X}
    {l : ℕ} (G : Spectral.Grid δ (side l))

structure Rations (G : Spectral.Grid δ (side l)) (i : I) (m w : ℕ) [NeZero w]
    (K ν t U μ β θ : ℝ) (N : ℕ) : Prop where
  stock : Census.Face.readings G w t U μ β (baseDensity I K ν) i N
  lists : fundedLists G t U μ β i w (Heat.bias w)
    (seedRate I m w (physicalFactor K)) θ (occupancyCap I K ν) N

theorem Season.stock [NeZero w] (h : 𝕋₅) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t U β : ℝ, 0 < t → 0 < U → t/U < ε →
      winter K₃ ≤ ν*(β*AH.scale t U) → ∀ l : ℕ, 4*w ≤ side l →
      ∀ θ ∈ Set.Icc (0:ℝ) (1/4), ∀ᶠ n in atTop,
      (∀ i, Rations (Spectral.plane l) i m w K₃ ν t U (chem 2 t U ν) β θ n) ∧
      (∀ i, Rations (Spectral.cube l) i m w K₃ ν t U (chem 3 t U ν) β θ n) := by
  let _ := h.coupled.cold.ne
  obtain ⟨ε,hε,h₁⟩ := Census.Face.physical h.coupled.cold
  obtain ⟨ε',hε',h₂⟩ := h.coupled.electronic
  refine ⟨min ε ε',lt_min hε hε',?_⟩
  intro t U β ht hU hx hb l hl θ hθ
  have he := (winter_base K₃).trans hb
  have := h.width
  subst w
  filter_upwards [h₁ t U β ht hU (lt_min_iff.mp hx).1 he l hl,
    h₂ t U β ht hU (lt_min_iff.mp hx).2 he l hl θ hθ] with n ha hu
  exact ⟨fun i => ⟨by simpa [baseDensity] using ha.1 i,hu.1 i⟩,
    fun i => ⟨by simpa [baseDensity] using ha.2 i,hu.2 i⟩⟩

end AH.Mosaic.Atlas
