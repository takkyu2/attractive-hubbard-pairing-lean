module

public import Pairing.MosaicArea
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Separated coarse neighborhoods give disjoint arbitrary translated tests -/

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
omit [Fintype I]

open Veil Swarm Sweep.Beacon
variable {d' : C → C → ℕ} {B : ℕ} {c : C} {z : X}
variable [NeZero L]
local notation "π₂" => A.locate g o (4*w)
local notation "v₂" => A.vertex g o (4*w)

variable [NeZero w] (h : Mesh L n (4*w)) (hd : Measure d')
    (hi : ∀ a b, d' a b ≤ d a b)
include h hi

omit [Fintype X] in
theorem oneBox (hz : Covers g w z x) : d' (π₂ z) (π₂ x) ≤ 1 :=
  (hi ..).trans (A.coarse g o h (covers_shift g hz) (by simp))

omit [Fintype X] in
theorem cornerNear (c : C) (b : I → Bool) :
    d' (π₂ (splitPoint g (4*w) (v₂ c) b)) c ≤ 1 := by
  have he := A.inner g o h (center_covered g w (v₂ c))
  have hh := A.coarse g o h (splitShift (w := 4*w) g (v₂ c) b)
    (r := 1) (by simp)
  rw [he] at hh
  exact (hi ..).trans ((A.measure.symm ..).trans_le hh)

include hd in
theorem spread (r : ℕ) : SpreadBoxes g w d' r (area π₂ d' r) := by
  intro a b hab z hz z' hz' x hx hx'
  have ha := (hd.tri _ _ _).trans (Nat.add_le_add
    ((hd.symm _ _).trans_le (in_area.mp hz)) (A.oneBox g o h hi hx))
  have hb := (hd.tri _ _ _).trans (Nat.add_le_add
    ((hd.symm _ _).trans_le (in_area.mp hz')) (A.oneBox g o h hi hx'))
  exact Nat.not_lt.mpr ((hd.tri ..).trans
    (Nat.add_le_add ha ((hd.symm ..).trans_le hb))) hab

end Atlas

end AH.Mosaic
