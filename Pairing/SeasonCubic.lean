module

public import Pairing.SeasonAvoid
public import Pairing.SeasonCharges
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A distance-independent lower bound in the cubic electronic system -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic.Atlas
open Function QXY.Ray Veil Swarm Sweep.Beacon Census.Group.Heat Census.Group.Heat.Motion Census.Group Records Sweep Thinning Filter Topology Passage Fibre Fibre.Lane Label Quotas Cubic Plate QXY.Dipole

variable {I : Type} [Fintype I] {K ν H ξ η t U μ β σ : ℝ}
    {r w m a A B k N q W m' n' : ℕ} {i : I}

namespace Design.Dilute.Schedule

variable {P : Design (Fin 3) K} {q₁ B₁ : ℝ} {k₁ l n : ℕ}
    {V : P.Dilute H (tune (penny 1 q₁ ^ 2)) ν} [NeZero V.w]
    {i : Fin 3} {S : V.Schedule i}

set_option maxHeartbeats 2500000 in
theorem Supply.cubic_lower
    (h : S.Supply (Spectral.cube l) (space n) t U μ β)
    (hp : Label.Prices P.fraction 1 H B₁ q₁ k₁)
    (x y : AH.Cube l) (hxy : ¬Photo.adjacent (AH.cubic l) x y) :
    (1/2)/(2178*V.σ^3*2)/2 ≤ G (AH.cubic l) t U μ β x y := by
  obtain ⟨p,hg,hs,_,ha⟩ := avoid (room_for_two i (Spectral.cube l)) hxy
  rw [← ha]
  apply Edition.pair_lower (i₀ := i)
  refine (h.obtain_samples (cubic_streets n) 0 hs).mono ?_
  rintro j ⟨s,z,Y,Ω,hY,hΩ,D₀,he⟩
  let a := (space n).locate (Spectral.cube l) 0 (4*V.w)
  have hd : a ∘ p = pins3 (a (p false)) (a (p true)) := by funext b; cases b <;> rfl
  have hw : watchMetric (Fin 3) (@Cubic.gap n) = Cubic.gap := by
    simp [watchMetric]
  rw [hw,hd] at he
  have hb := he.half
  rw [div_eq_inv_mul,← one_div] at hb
  rw [← P.fraction_cancel z] at hp
  exact D₀.three_pin he.opened he.central hg he.positive hb hp he.ready.some he.marks

end Design.Dilute.Schedule

end AH.Mosaic.Atlas
