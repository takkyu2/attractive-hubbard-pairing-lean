module

public import Pairing.MosaicCorner
public import Pairing.MosaicAtlas
public import Pairing.FanBall
public import Pairing.BoxMap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two-way metric estimates for a periodic grid and a translated coarse atlas -/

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

def locate (w : ℕ) (x : X) : C :=
  A.view.symm fun i => parcel n w (Cell.coord g o x i)

theorem axis (x : X) (w : ℕ) (i : I) :
    A.view (A.locate g o w x) i = parcel n w (Cell.coord g o x i) := by
  rw [locate,Equiv.apply_symm_apply]

include A in
theorem measure : Veil.Measure d := by
  refine ⟨fun x => Nat.eq_zero_of_le_zero ((A.dist_le ..).mpr fun i => Close.refl ..),
    fun x y => le_antisymm ?_ ?_,fun x y z => ?_⟩
  · exact (A.dist_le ..).mpr fun i => ((A.dist_le y x _).mp le_rfl i).symm
  · exact (A.dist_le ..).mpr fun i => ((A.dist_le x y _).mp le_rfl i).symm
  exact (A.dist_le ..).mpr fun i => ((A.dist_le x y _).mp le_rfl i).chain
    ((A.dist_le y z _).mp le_rfl i)

theorem close_iff (x y : X) (r : ℕ) :
    inBox g r (y-x) ↔ ∀ i, Close r (Cell.coord g o x i) (Cell.coord g o y i) := by
  have hm (a : ℤ) : |(a:ℝ)| ≤ (r:ℝ) ↔ a.natAbs ≤ r := by
    rw [← Nat.cast_le (α := ℝ) (m := a.natAbs) (n := r),
      ← Int.cast_natCast a.natAbs,Int.natCast_natAbs,Int.cast_abs]
  have he (u : I → ℤ) : Census.Group.Heat.Motion.project g u = y-x ↔
      ∀ i, (u i : ZMod L) = Cell.coord g o y i - Cell.coord g o x i := by
    rw [← g.lay.symm.injective.eq_iff,Census.Group.Heat.Motion.project,
      g.lay.symm_apply_apply,← sub_sub_sub_cancel_right y x o,map_sub,funext_iff]
    exact Iff.rfl
  constructor
  · rintro ⟨u,hu,hv⟩ i
    exact ⟨u i,(he u).mp hu i,(hm _).mp (hv i)⟩
  intro h
  choose u hu hv using h
  exact ⟨u,(he u).mpr hu,fun i => (hm _).mpr (hv i)⟩

local notation "π₁" => A.locate g o w
variable [NeZero L] (h : Mesh L n w)
include h

theorem coarse (hxy : inBox g R (y-x)) (hr : R ≤ ↑(r*w)) :
    d (π₁ x) (π₁ y) ≤ r := by
  apply (A.dist_le ..).mpr
  intro i
  rw [axis,axis]
  exact h.toParcel _ _ _ ((close_iff g o x y _).mp (hxy.mono g hr) i)

theorem fine (hxy : d (π₁ x) (π₁ y) ≤ r) (hr : (↑((2*r+4)*w):ℝ) ≤ R) :
    inBox g R (y-x) := by
  refine inBox.mono g ((close_iff g o x y _).mpr fun i => h.fromParcel ?_) hr
  rw [← A.axis,← A.axis]
  exact (A.dist_le ..).mp hxy i

end Atlas

end AH.Mosaic
