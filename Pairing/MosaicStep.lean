module

public import Pairing.Mosaic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The last cell absorbs the entire remainder at the periodic seam -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic
open Function QXY QXY.Ray QXY.Dipole Assigned

variable {n L w m k : ℕ} {I X : Type} [Fintype I] [Fintype X] [AddCommGroup X]
  {δ : I → X}

theorem at_seam (x : QXY.Coord n) :
    x = column n ↔ x.val+1 = QXY.side n := by
  have he : (column n).val = QXY.side n-1 :=
    ZMod.val_natCast_of_lt (by unfold QXY.side; omega)
  constructor
  · rintro rfl; rw [he]; unfold QXY.side; omega
  intro h
  exact ZMod.val_injective _ (by omega)

namespace Mesh
variable (h : Mesh L n w)
include h

theorem next (x : QXY.Coord n) :
    small L ((corner w (x+1):ℤ) - corner w x + L * if x = column n then (1:ℤ) else 0) := by
  have hl := h.large
  simp only [small,corner,plus_one_val,at_seam]
  by_cases he : x.val+1 = QXY.side n
  · have hu := h.fits
    have hv := h.more
    rw [← he,Nat.succ_mul] at hu
    rw [← he,Nat.succ_mul,Nat.succ_mul] at hv
    simp only [he,ite_true,zero_mul,Nat.cast_zero,zero_sub,mul_one]
    rw [abs_of_nonneg (by omega)]
    omega
  simp only [ite_eq_right he,mul_zero,add_zero,Nat.succ_mul,Nat.cast_add]
  rw [show ((x.val * w:ℕ):ℤ) + w - ↑(x.val * w) = w by ring,abs_of_nonneg (by omega)]
  omega

def origin (w : ℕ) (a : Bool) (c : Site n) : ℤ := corner w (QXY.coord a c)

theorem edge (a : Bool) (e : Bond n) :
    small L (origin w a (tip e) - origin w a e.1 + L * seam a e) := by
  rw [origin,origin,QXY.coord_tip]
  change small L (_ + (L:ℤ) * (if e.2 = a ∧ QXY.coord a e.1 = column n then (1:ℤ) else 0))
  by_cases he : e.2 = a
  · simp only [he,ite_true,true_and]
    exact h.next _
  simp [he,small]

theorem chart [NeZero L] {K Y : Type} (a : Bool) (f : Y → ZMod L) (d : Y → K × Site n)
    (hd : ∀ y, QXY.coord a (d y).2 = parcel n w (f y)) :
    Chart (Stack.lift K Prod.fst) (Stack.lift K tip) d L (fun y => (f y).val)
      (fun c => origin w a c.2) (fun e => seam a e.2) := by
  refine ⟨fun y => ?_,fun e => h.edge a e.2⟩
  rw [origin,hd]
  exact h.near _

end Mesh
end AH.Mosaic
