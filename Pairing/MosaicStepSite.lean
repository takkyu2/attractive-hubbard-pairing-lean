module

public import Pairing.MosaicGrid
public import Pairing.Contact
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Every nearest-neighbor electronic index changes coarse position by at most one -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic
open Function QXY QXY.Ray QXY.Dipole Assigned

variable {n L w m k : ℕ} {I X : Type} [Fintype I] [Fintype X] [AddCommGroup X]
  {δ : I → X}

open Spectral Census.Group.Heat.Motion Sweep.Panel
namespace Atlas
variable {C : Type} {d : C → C → ℕ} (A : Atlas I C n d)
    (g : Grid δ L) (o : X) {x y : X} {r : ℕ} {R : ℝ}
omit [Fintype I] [Fintype X]
local notation "π₁" => A.locate g o w

variable [NeZero L] (h : Mesh L n w)
include h

theorem along (x : X) (i : I) : d (π₁ x) (π₁ (x+δ i)) ≤ 1 := by
  apply (A.dist_le ..).mpr
  intro j
  rw [axis,axis,Cell.coord_step,Pi.add_apply,Spectral.axis]
  split
  · simpa only [Nat.cast_one] using h.oneParcel (Cell.coord g o x j) 1 h.pos
  rw [add_zero]
  exact Close.refl ..

theorem step (x y : X) (hxy : nextTo δ x y) : d (π₁ x) (π₁ y) ≤ 1 := by
  obtain ⟨⟨⟨z,i⟩,b⟩,rfl,rfl⟩ := hxy
  cases b
  · exact A.along g o h z i
  exact (A.measure.symm ..).trans_le (A.along g o h z i)

end Atlas

end AH.Mosaic
