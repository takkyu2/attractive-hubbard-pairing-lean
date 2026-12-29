module

public import Pairing.SeasonAvoid
public import Pairing.SeasonRadial
public import Pairing.SeasonCharges
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An algebraic lower bound at the physical radius on square tori -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic.Atlas
open Function QXY.Ray Veil Swarm Sweep.Beacon Census.Group.Heat Census.Group.Heat.Motion Census.Group Records Sweep Thinning Filter Topology Passage Fibre Fibre.Lane Label Quotas Cubic Plate QXY.Dipole

variable {I : Type} [Fintype I] {K ν H ξ η t U μ β σ : ℝ}
    {r w m a A B k N q W m' n' : ℕ} {i : I}

namespace Design.Dilute.Schedule

theorem align_rates {u v D : ℝ} (R : Plate.Rates u D) (he : v = u) :
    ∃ R' : Plate.Rates v D, R'.H = R.H := by
  subst v
  exact ⟨R,rfl⟩

def exponent := 384*softness

theorem exponent_pos : 0 < exponent := mul_pos (by norm_num) soft_pos

def floor2 (σ : ℝ) := reward 192 / 4 * (1/2) / (σ^2*2) / 2

theorem floor2_pos (hs : 0 < σ) : 0 < floor2 σ := by
  have := reward_pos 192
  unfold floor2
  positivity

variable {P : Design Bool K} {l n : ℕ}
    {V : P.Dilute H (tune Veil.planar) ν} [NeZero V.w]
    {i : Bool} {S : V.Schedule i}

set_option maxHeartbeats 2600000 in
theorem Supply.square_lower (h : S.Supply (Spectral.plane l) (plane n) t U μ β)
    (R : Plate.Rates P.fraction P.ratio) (hR : R.H = H) (hH : 1 ≤ H)
    (x y : AH.Plane l) (hxy : ¬Photo.adjacent (AH.square l) x y) :
    floor2 V.σ * (1+(AH.R (y-x):ℝ))^(-exponent) ≤ G (AH.square l) t U μ β x y := by
  obtain ⟨p,hg,hs,hp,ha⟩ := avoid (room_for_two i (Spectral.plane l)) hxy
  rw [← ha,← hp]
  let a := (plane n).locate (Spectral.plane l) (p false) (4*V.w)
  let w₂ := a (p true)
  have hd : a ∘ p = Park.pins w₂ := by
    funext b
    cases b
    · exact plane_origin _
    rfl
  have hw : watchMetric Bool (@dist n) = Dyadic.metric dist := by simp [watchMetric]
  have hz : QXY.R w₂ ≤ AH.R (p true-p false) := by
    obtain ⟨_,_,hr⟩ := h.meshes
    obtain ⟨_,_,_,_,_,hr'⟩ := Filter.Frequently.exists (hr 0)
    exact radial hr'.mesh _ _
  have hq := floor2_pos (zero_lt_one.trans_le V.season.large)
  have hv : floor2 V.σ * (1+(QXY.R w₂:ℝ))^(-exponent) =
      reward 192 * (1+(QXY.R w₂:ℝ))^(-(384*softness):ℝ)/4*(1/2)/(V.σ^2*2)/2 := by
    unfold floor2 exponent
    ring
  refine le_trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) (add_le_add_right (Nat.cast_le.mpr hz) 1)
      (neg_nonpos.mpr exponent_pos.le)) hq.le) ?_
  rw [hv]
  apply Edition.pair_lower (i₀ := i)
  refine (h.obtain_samples (planar_streets n) (p false) hs).mono ?_
  rintro j ⟨s,z,Y,Ω,hY,hΩ,D₀,he⟩
  rw [hw,hd] at he
  have hb := he.half
  rw [div_eq_inv_mul,← one_div] at hb
  obtain ⟨R',hr⟩ := align_rates R (P.fraction_cancel z)
  refine D₀.two_pin he.opened he.central hg he.positive hb R' ?_ he.ready.some ?_
  · rw [hr.trans hR]
    exact P.population_bound hH
  rw [hr.trans hR]
  exact he.marks

end Design.Dilute.Schedule

end AH.Mosaic.Atlas
