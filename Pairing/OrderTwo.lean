module

public import Pairing.OrderFields
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Algebraic lower and upper bounds in the square-lattice electronic system -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Ordered
open Filter Topology Mosaic.Atlas Mosaic.Atlas.Design Mosaic.Atlas.Design.Dilute Mosaic.Atlas.Design.Dilute.Schedule Census.Group

variable {t U ν β μ K ε c : ℝ} {l : ℕ}

theorem square_pairs (hk : 10^25 ≤ K) :
    ∀ᶠ ν in 𝓝[>] (0:ℝ), Realized K ν (SquarePairs K ν) := by
  obtain ⟨P⟩ := design (I := Bool) (.inl Fintype.card_bool) hk
  have hx := Fibre.tuned Veil.planar_pos
  have hy := tune_one Veil.planar_pos
  obtain ⟨Q,hH,ha⟩ := P.sheet_rates hx hy
  filter_upwards [small hk,P.dilute ha hx] with ν hv hV
  obtain ⟨V⟩ := hV
  let : NeZero V.w := ⟨V.width_pos.ne'⟩
  obtain ⟨S⟩ := V.schedule false hx hy
  obtain ⟨ε,he,hs⟩ := S.planar hx hy
  refine ⟨cutoff ν ε,limitSize ν S.lower,hv.positive he,?_⟩
  intro t U β ht hu h hw l hl
  obtain ⟨hl₁,hl₂⟩ := size_test hl
  have hr := hv.region ht hu h hw
  obtain ⟨ha,hb,hc⟩ := planar_density hr l hl₂ hv.base hv.size
  have hg := hs t U β ht hu (lt_min_iff.mp h).1 hw l hl₁
  refine ⟨ha,hb,hc,?_,planar_upper hr hv.base hl₂,power_pos hr hv.base⟩
  intro x y
  by_cases hj : Photo.adjacent (square l) x y
  · exact (hv.close2 _).trans (square_adjacent hr hl₂ hv.base hv.size hv.tiny x y hj)
  exact le_trans (mul_le_mul_of_nonneg_right (hv.bound2 V.season.large (hv.control V))
    (by positivity)) (hg.square_lower Q rfl hH x y hj)

end AH.Ordered
