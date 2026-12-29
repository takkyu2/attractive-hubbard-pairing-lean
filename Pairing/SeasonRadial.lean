module

public import Pairing.SeasonWinter
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # No increase in the two-dimensional periodic radius after translating the grid -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic.Atlas
open Function QXY.Ray Veil Swarm Sweep.Beacon Census.Group.Heat Census.Group.Heat.Motion Census.Group Records Sweep Thinning Filter Topology Passage

variable {I : Type} [Fintype I] {K ν H ξ η t U μ β σ : ℝ}
    {r w m a A B k N q W m' n' : ℕ} {i : I}

variable {l n : ℕ}

theorem radial_parcel (h : Mesh (AH.side l) n w) (z : AH.Coord l) :
    QXY.rad (parcel n w z) ≤ AH.rad z := by
  unfold QXY.rad AH.rad
  rw [parcel_val]
  refine le_min ((min_le_left ..).trans ((min_le_left ..).trans (Nat.div_le_self ..))) ?_
  refine (min_le_right ..).trans ?_
  have hz := z.val_lt
  by_cases hs : z.val/w ≤ QXY.side n - 1
  · rw [min_eq_left hs]
    have hi := (Nat.div_lt_iff_lt_mul h.pos).mp (Nat.lt_succ_self (z.val/w))
    rw [Nat.succ_eq_add_one] at hi
    have he : z.val/w+1 ≤ QXY.side n := by unfold QXY.side at *; omega
    have ha := Nat.mul_le_mul_right w he
    have hb := Nat.le_mul_of_pos_right (QXY.side n - (z.val/w+1)) h.pos
    rw [Nat.sub_mul] at hb
    have hc := h.fits
    omega
  rw [min_eq_right (by omega)]
  omega

theorem plane_image (x y : AH.Plane l) :
    (plane n).locate (Spectral.plane l) x w y =
      (parcel n w (y-x).1,parcel n w (y-x).2) := rfl

theorem plane_origin (x : AH.Plane l) :
    (plane n).locate (Spectral.plane l) x w x = 0 := by
  simp [plane_image,parcel]

theorem radial (h : Mesh (AH.side l) n w) (x y : AH.Plane l) :
    QXY.R ((plane n).locate (Spectral.plane l) x w y) ≤ AH.R (y-x) := by
  rw [plane_image]
  exact max_le_max (radial_parcel h _) (radial_parcel h _)

end AH.Mosaic.Atlas
