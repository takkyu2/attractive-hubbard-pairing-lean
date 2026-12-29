module

public import Pairing.PlatePins
public import Pairing.PlateObserved

/-! # The planar comparison with constants chosen before the torus -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Label
open Function QXY.Ray Quotas


variable {C E J Ω : Type} [Fintype C] [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → C} {η Z B H : ℝ} {m k : ℕ} {z : Bool}
  {μ : Mean Ω}

open QXY QXY.Dipole Plate
variable {n : ℕ} {a : Site n} {D : ℝ} {T : Rates η D}
  {L : Plan Prod.fst tip (Park.pins a) η J} {x : Ω → L.Out}

attribute [local instance] keys

namespace Plan.Samples

variable (h : L.Samples μ x Z) (hz : 0 < Z)
  (hc : L.room (D*T.H)) (hs : L.Offered μ x T.H)
include h hz hc hs

theorem sound :
    Sound T L.book μ (fun o => L.index (x o)) (fun o => L.current (x o)) Z :=
  ⟨h.observed,hz,fun _ hf => hc.capacity hf,h.dual hz hs⟩

theorem two :
    reward 192 * (1+(QXY.R a:ℝ)) ^ (-(384*softness) : ℝ) * (Z/4) ≤
      L.openSum true + L.openSum false :=
  ((h.sound hz hc hs).pair (A := L.pinned) (h.ready_pins hz hs)).trans
    (add_le_add (L.upper true) (L.upper false))

theorem winding (d : Bool) (v : L.Key → ℝ) :
    reward 8 / 32 ≤ μ (fun o => (v (L.index (x o)) + Park.crossings n (L.current (x o)) d)^2) :=
  (h.sound hz hc hs).wind d v

end Plan.Samples
end AH.Label
