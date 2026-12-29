module

public import Pairing.OrderFields
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Unconditional three-dimensional off-diagonal long-range order in the full Gibbs trace -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Ordered
open Filter Topology Mosaic.Atlas Mosaic.Atlas.Design Mosaic.Atlas.Design.Dilute Mosaic.Atlas.Design.Dilute.Schedule Census.Group

variable {t U ν β μ K ε c : ℝ} {l : ℕ}

theorem cubic_pairs (hk : 10^25 ≤ K) :
    ∀ᶠ ν in 𝓝[>] (0:ℝ), Realized K ν (CubicPairs K ν) := by
  obtain ⟨P⟩ := design (I := Fin 3) (.inr (Fintype.card_fin 3)) hk
  obtain ⟨q,k,H,B,hx,hy,ha,hp⟩ := P.cubic_rates
  filter_upwards [small hk,P.dilute ha hx] with ν hv hV
  obtain ⟨V⟩ := hV
  let : NeZero V.w := ⟨V.width_pos.ne'⟩
  obtain ⟨S⟩ := V.schedule 0 hx hy
  obtain ⟨ε,he,hs⟩ := S.cubic hx hy
  refine ⟨cutoff ν ε,limitSize ν S.lower,hv.positive he,?_⟩
  intro t U β ht hu h hw l hl
  obtain ⟨hl₁,hl₂⟩ := size_test hl
  have hr := hv.region ht hu h hw
  obtain ⟨ha,hb,hc⟩ := cubic_density hr l hl₂
  have hg := hs t U β ht hu (lt_min_iff.mp h).1 hw l hl₁
  have ht₁ : ∀ x y, lower3 K ν ≤ G (AH.cubic l) t U (chem 3 t U ν) β x y := by
    intro x y
    by_cases hj : Photo.adjacent (AH.cubic l) x y
    · exact hv.close3.trans (cubic_adjacent hr hl₂ hv.tiny x y hj)
    exact (hv.bound3 V.season.large (hv.control V)).trans (hg.cubic_lower hp x y hj)
  exact ⟨ha,hb,hc,ht₁,macroscopic ht₁⟩

end AH.Ordered
