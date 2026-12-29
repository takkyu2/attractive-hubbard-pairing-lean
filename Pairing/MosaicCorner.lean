module

public import Pairing.MosaicParcel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Return from the coarse distance to physical coordinates including the seam -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic
open Function QXY QXY.Ray QXY.Dipole Assigned

variable {n L w m k : ℕ} {I X : Type} [Fintype I] [Fintype X] [AddCommGroup X]
  {δ : I → X}

namespace Mesh
variable (h : Mesh L n w)
include h

theorem cornerStep (x : QXY.Coord n) (a : ℕ) (ha : a ≤ 1) :
    Close (2*w) (corner w x : ZMod L) (corner w (x+(a:QXY.Coord n)) : ZMod L) := by
  rcases Nat.eq_zero_or_pos a with e|e
  · rw [e,Nat.cast_zero,add_zero]
    exact Close.refl ..
  rw [show a = 1 by omega,Nat.cast_one]
  unfold corner
  rw [plus_one_val]
  split
  next he =>
    have hu := h.fits
    have hv := h.more
    rw [← he,Nat.succ_mul] at hu
    rw [← he,Nat.succ_mul,Nat.succ_mul] at hv
    refine ⟨(L:ℤ)-↑(x.val*w),?_,by omega⟩
    rw [Int.cast_sub,Int.cast_natCast,ZMod.natCast_self,Int.cast_natCast,zero_mul,Nat.cast_zero]
  next =>
    rw [Nat.succ_mul x.val,Nat.cast_add]
    exact Close.shift _ (by omega)

theorem cornerWalk {x y : QXY.Coord n} {r : ℕ} (hxy : Close r x y) :
    Close (r*(2*w)) (corner w x : ZMod L) (corner w y : ZMod L) := by
  have h' : Close (r*1) x y := by simpa using hxy
  exact h'.transport (f := fun z => (corner w z : ZMod L)) h.cornerStep

variable [NeZero L]

theorem back (x : ZMod L) : Close (2*w) (corner w (parcel n w x) : ZMod L) x := by
  obtain ⟨h₁,h₂⟩ := h.bounds x
  exact ⟨(x.val:ℤ)-↑(corner w (parcel n w x)),by simp,by omega⟩

theorem fromParcel {x y : ZMod L} {r : ℕ}
    (hxy : Close r (parcel n w x) (parcel n w y)) : Close ((2*r+4)*w) x y := by
  rw [show (2*r+4)*w = 2*w+r*(2*w)+2*w by ring]
  exact ((h.back x).symm.chain (h.cornerWalk hxy)).chain (h.back y)

end Mesh

end AH.Mosaic
