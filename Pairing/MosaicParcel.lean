module

public import Pairing.MosaicClose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A physical step of one cell width crosses at most one cell boundary -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Mosaic
open Function QXY QXY.Ray QXY.Dipole Assigned

variable {n L w m k : ℕ} {I X : Type} [Fintype I] [Fintype X] [AddCommGroup X]
  {δ : I → X}

namespace Mesh
variable [NeZero L] (h : Mesh L n w)
include h

theorem oneParcel (x : ZMod L) (a : ℕ) (ha : a ≤ w) :
    Close 1 (parcel n w x) (parcel n w (x+(a:ZMod L))) := by
  have hl := h.large
  have hu := h.fits
  have hx := x.val_lt
  have hn : 0 < QXY.side n := by unfold QXY.side; omega
  have he : (x+(a:ZMod L)).val = (x.val+a)%L := by
    rw [ZMod.val_add,ZMod.val_natCast_of_lt (by omega)]
  unfold parcel
  by_cases hw : x.val+a < L
  · rw [he,Nat.mod_eq_of_lt hw]
    have h₁ := Nat.div_le_div_right (c := w) (show x.val ≤ x.val+a by omega)
    have h₂ : (x.val+a)/w < x.val/w+1+1 := by
      rw [Nat.div_lt_iff_lt_mul h.pos,Nat.succ_mul]
      have := (Nat.div_lt_iff_lt_mul h.pos).mp (Nat.lt_succ_self (x.val/w))
      exact Nat.add_lt_add_of_lt_of_le this ha
    have hd : ∃ b : ℕ, b ≤ 1 ∧
        min ((x.val+a)/w) (QXY.side n-1) = min (x.val/w) (QXY.side n-1) + b :=
      ⟨min ((x.val+a)/w) (QXY.side n-1) - min (x.val/w) (QXY.side n-1),by omega,by omega⟩
    obtain ⟨b,hb,hb'⟩ := hd
    rw [hb',Nat.cast_add]
    exact Close.shift _ hb
  have hlast : QXY.side n-1 ≤ x.val/w := by
    rw [Nat.le_div_iff_mul_le h.pos]
    have : (QXY.side n - 1)*w + w = QXY.side n*w := by
      rw [← Nat.succ_mul,show (QXY.side n-1).succ = QXY.side n by omega]
    omega
  have hz : (x.val+a)%L/w = 0 := by
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    exact Nat.div_eq_of_lt (by omega)
  rw [he,hz,min_eq_right hlast,min_eq_left (Nat.zero_le _),Nat.cast_zero]
  refine ⟨1,?_,by simp⟩
  rw [Int.cast_one,eq_sub_iff_add_eq,add_comm,← Nat.cast_succ,show (QXY.side n-1).succ = QXY.side n by omega]
  exact ZMod.natCast_self _

theorem toParcel (x y : ZMod L) (r : ℕ) (hxy : Close (r*w) x y) :
    Close r (parcel n w x) (parcel n w y) := by
  simpa only [Nat.mul_one] using hxy.transport (f := parcel n w) h.oneParcel

end Mesh

end AH.Mosaic
