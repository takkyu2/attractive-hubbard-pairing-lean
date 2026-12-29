module

public import Pairing.SeasonSupplyGrid
public import Pairing.SeasonSpace
public import Pairing.SeasonPlane
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform control of the two physical grids before choosing volume or temperature -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic.Atlas
open Function QXY.Ray Veil Swarm Sweep.Beacon Census.Group.Heat Census.Group.Heat.Motion Census.Group Records Sweep Thinning Filter Topology Passage

variable {I : Type} [Fintype I] {K ν H ξ η t U μ β σ : ℝ}
    {r w m a A B k N q W m' n' : ℕ} {i : I}

namespace Design.Dilute.Schedule

section
variable {P : Design (Fin 3) K} {V : P.Dilute H ξ ν} [NeZero V.w]
    {i : (Fin 3)} (S : V.Schedule i)

theorem cubic (hx : 0 < ξ) (hy : ξ ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t U β : ℝ, 0 < t → 0 < U → t/U < ε →
      winter K ≤ ν*(β*AH.scale t U) →
      ∀ l, S.lower ≤ l → S.Supply (Spectral.cube l) (space (AH.side l/(4*V.w)-4))
        t U (chem 3 t U ν) β := by
  obtain ⟨x,e,he,ha⟩ := S.cutoff hx hy
  obtain ⟨f,hf,hb⟩ := V.season.cubic S.sizes S.delay S.offer S.positive
  refine ⟨min e f,lt_min he hf,?_⟩
  intro t U β ht hU h hw l hl
  obtain ⟨m',hm,hg⟩ := hb t U β ht hU (lt_min_iff.mp h).2 hw
  have hz := S.large (Spectral.cube l) hl
  exact ⟨hz,⟨x,ha _ _ ht hU (lt_min_iff.mp h).1⟩,m',hm,hg l hz.cells⟩

end

section
variable {P : Design Bool K} {V : P.Dilute H ξ ν} [NeZero V.w]
    {i : Bool} (S : V.Schedule i)

theorem planar (hx : 0 < ξ) (hy : ξ ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t U β : ℝ, 0 < t → 0 < U → t/U < ε →
      winter K ≤ ν*(β*AH.scale t U) →
      ∀ l, S.lower ≤ l → S.Supply (Spectral.plane l) (plane (AH.side l/(4*V.w)-4))
        t U (chem 2 t U ν) β := by
  obtain ⟨x,e,he,ha⟩ := S.cutoff hx hy
  obtain ⟨f,hf,hb⟩ := V.season.planar S.sizes S.delay S.offer S.positive
  refine ⟨min e f,lt_min he hf,?_⟩
  intro t U β ht hU h hw l hl
  obtain ⟨m',hm,hg⟩ := hb t U β ht hU (lt_min_iff.mp h).2 hw
  have hz := S.large (Spectral.plane l) hl
  exact ⟨hz,⟨x,ha _ _ ht hU (lt_min_iff.mp h).1⟩,m',hm,hg l hz.cells⟩

end

end Design.Dilute.Schedule

end AH.Mosaic.Atlas
