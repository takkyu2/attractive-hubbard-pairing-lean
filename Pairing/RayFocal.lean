module

public import Pairing.RayCurve
public import Pairing.RayFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Disjoint transverse digit values even after integer rounding and periodic projection -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Cubic.RayPath
open QXY QXY.Ray Function


variable {Ω : Type} {μ : Mean Ω} {m s t w i j b n : ℕ} {a c : ℝ}
  {f : ℕ → Ω → ℝ}

variable {o o' : Sample w} {d : Bool} {x x' : Color i} {r : ℕ}

namespace Block

variable (h : Block w i b s t) (o : Sample w) (v : Bool → ℤ)

theorem line_past (d : Bool) (x : Color i) (hj : fold w j ≤ s) :
    line v (h.write o x) d j = line v o d j := by rw [line,run,h.past o x d hj]; rfl

theorem line_shift (d : Bool) (x x' : Color i) (hj : fold w j = t) :
    line v (h.write o x) d j + (x' d).val = line v (h.write o x') d j + (x d).val := by
  unfold line
  rw [← Int.floor_add_natCast,← Int.floor_add_natCast]
  congr 1
  unfold run
  rw [hj]
  linarith [h.difference o x x' d]

theorem identify (hn : 2*w ≤ QXY.side n) (hj : fold w j = t) (d : Bool)
    (he : (line v (h.write o x) d j : QXY.Coord n) = line v (h.write o x') d j) :
    x d = x' d := by
  have hh := congrArg (fun z : ℤ => (z : QXY.Coord n)) (h.line_shift o v d x x' hj)
  simp only [Int.cast_add,Int.cast_natCast,he,add_right_inj] at hh
  have ht : t ≤ w := by rw [← hj,fold]; omega
  have hl : 8^i ≤ QXY.side n :=
    (Nat.pow_le_pow_left (by decide : 8 ≤ 16) i).trans
      ((Nat.le_mul_of_pos_left _ (Nat.succ_pos b)).trans (h.stop.trans (by omega)))
  have hg := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hh
  rw [Nat.mod_eq_of_lt ((x' d).isLt.trans_le hl),Nat.mod_eq_of_lt ((x d).isLt.trans_le hl)] at hg
  exact Fin.ext hg.symm

end Block
end AH.Cubic.RayPath
