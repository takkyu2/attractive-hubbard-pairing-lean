module

public import Pairing.OrderThree
public import Pairing.OrderTwo
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Simultaneous pair bounds with a common positive coupling interval -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Ordered
open Filter Topology Mosaic.Atlas Mosaic.Atlas.Design Mosaic.Atlas.Design.Dilute Mosaic.Atlas.Design.Dilute.Schedule Census.Group

variable {t U ν β μ K ε c : ℝ} {l : ℕ}

theorem pairs (hk : 10^25 ≤ K) :
    ∀ᶠ ν in 𝓝[>] (0:ℝ), Realized K ν (fun t U β l =>
      CubicPairs K ν t U β l ∧ SquarePairs K ν t U β l) :=
  ((cubic_pairs hk).and (square_pairs hk)).mono fun _ he => he.1.both he.2

theorem pair_interval (hk : 10^25 ≤ K) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν, 0 < ν → ν ≤ ν₀ →
      0 < lower3 K ν ∧ 0 < coefficient2 K * ν ∧
      ∃ (ε : ℝ) (N : ℕ), 0 < ε ∧ ∀ t U β : ℝ, 0 < t → 0 < U → t/U < ε →
        winter K ≤ ν*(β*scale t U) → ∀ l, N ≤ l →
          CubicPairs K ν t U β l ∧ SquarePairs K ν t U β l := by
  obtain ⟨a,ha,he⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp ((small hk).and (pairs hk))
  refine ⟨a,ha,?_⟩
  intro ν hv hn
  obtain ⟨hs,hp⟩ := he (show ν ∈ Set.Ioc 0 a from ⟨hv,hn⟩)
  exact ⟨hs.lower3_pos,mul_pos (coefficient2_pos hk) hv,hp⟩

end AH.Ordered
