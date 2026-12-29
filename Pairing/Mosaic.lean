module

public import Pairing.AxisScore
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A coarse periodic axis without a divisibility assumption -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic
open Function QXY QXY.Ray QXY.Dipole Assigned

variable {n L w m k : ℕ} {I X : Type} [Fintype I] [Fintype X] [AddCommGroup X]
  {δ : I → X}

structure Mesh (L n w : ℕ) : Prop where
  pos : 0 < w
  fits : QXY.side n*w ≤ L
  more : L < (QXY.side n+1)*w
  large : 16*w ≤ L

theorem mesh (hw : 0 < w) (hl : 16*w ≤ L) :
    Mesh L (L/w-4) w := by
  have he : QXY.side (L/w-4) = L/w :=
    Nat.sub_add_cancel (le_trans (by decide : 4 ≤ 16) ((Nat.le_div_iff_mul_le hw).mpr hl))
  refine ⟨hw,by rw [he]; exact Nat.div_mul_le_self ..,?_,hl⟩
  rw [he]
  exact (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self _)

def parcel (n w : ℕ) (x : ZMod L) : QXY.Coord n :=
  ↑(min (x.val/w) (QXY.side n-1))

def corner (w : ℕ) (c : QXY.Coord n) : ℕ := c.val*w

theorem parcel_val (x : ZMod L) :
    (parcel n w x).val = min (x.val/w) (QXY.side n-1) :=
  ZMod.val_natCast_of_lt (lt_of_le_of_lt (min_le_right ..) (by unfold QXY.side; omega))

namespace Mesh
variable [NeZero L] (h : Mesh L n w)
include h

theorem bounds (x : ZMod L) :
    corner w (parcel n w x) ≤ x.val ∧ x.val < corner w (parcel n w x)+2*w := by
  rw [corner,parcel_val]
  refine ⟨(Nat.mul_le_mul_right w (min_le_left ..)).trans (Nat.div_mul_le_self ..),?_⟩
  rcases le_total (x.val/w) (QXY.side n-1) with hx|hx
  · have hh := (Nat.div_lt_iff_lt_mul h.pos).mp (Nat.lt_succ_self (x.val/w))
    rw [min_eq_left hx]
    rw [Nat.succ_mul] at hh
    omega
  rw [min_eq_right hx,← Nat.add_mul,show QXY.side n-1+2 = QXY.side n+1 by unfold QXY.side; omega]
  exact x.val_lt.trans h.more

theorem near (x : ZMod L) :
    small L ((x.val:ℤ) - corner w (parcel n w x)) := by
  obtain ⟨h₁,h₂⟩ := h.bounds x
  unfold small
  rw [abs_of_nonneg (by omega)]
  have := h.large
  omega

end Mesh
end AH.Mosaic
