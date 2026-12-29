module

public import Pairing.GridEnvelope
public import Pairing.Shapes
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Absolute periodic distance and changes of temporal resolution -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Sweep.Beacon
open Wire Spectral

variable {n m l k : ℕ}

theorem walk (z : Coord n) (k : ℕ) : rad (z + (k:Coord n)) ≤ rad z + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,← add_assoc]
    exact (Planar.rad_step _).1.trans (Nat.succ_le_succ ih)

theorem subadd (z w : Coord n) : rad (z+w) ≤ rad z + rad w := by
  have h (a c : Coord n) : rad (a+c) ≤ rad a + c.val := by
    simpa only [ZMod.natCast_zmod_val] using walk a c.val
  rcases le_total w.val (side n-w.val) with h₁|h₁
  · rw [show rad w = w.val from min_eq_left h₁]
    exact h z w
  by_cases hw : w = 0
  · simp [hw,rad]
  have : NeZero w := ⟨hw⟩
  rw [show rad w = side n-w.val from min_eq_right h₁,← ZMod.val_neg_of_ne_zero w,← Jastrow.rad_neg (z+w),
    neg_add,← Jastrow.rad_neg z]
  exact h _ _

theorem turn (z w : Coord n) : rad (z-w) = rad (w-z) := by
  rw [← Jastrow.rad_neg,neg_sub]

theorem through (x y z : Coord n) : rad (x-z) ≤ rad (x-y) + rad (y-z) :=
  by simpa only [sub_add_sub_cancel] using subadd (x-y) (y-z)

def stretch (n k : ℕ) (z : Coord m) : Coord n := ↑(z.val*k)

variable (h : side n = side m * k) (hk : 0 < k)

include h hk

theorem stretch_val (z : Coord m) : (stretch n k z).val = z.val*k := by
  apply ZMod.val_natCast_of_lt
  rw [h]
  exact Nat.mul_lt_mul_of_pos_right z.val_lt hk

omit hk in
theorem stretch_step (z : Coord m) : stretch n k (z+1) = stretch n k z + k := by
  unfold stretch
  rw [Planar.plus_one_val]
  split
  · rename_i he
    rw [zero_mul,Nat.cast_zero,← Nat.cast_add,← Nat.succ_mul,Nat.succ_eq_add_one,he,← h]
    exact (ZMod.natCast_self _).symm
  rw [Nat.succ_mul,Nat.cast_add]

omit hk in
theorem stretch_add (z w : Coord m) : stretch n k (z+w) = stretch n k z + stretch n k w := by
  have he (j : ℕ) : stretch n k (z+(j:Coord m)) = stretch n k z + (↑(j*k) : Coord n) := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.cast_succ,← add_assoc,stretch_step h,ih,Nat.succ_mul,
        Nat.cast_add,add_assoc]
  simpa only [ZMod.natCast_zmod_val] using! he w.val

theorem stretch_distance (z w : Coord m) :
    rad (stretch n k z - stretch n k w) = rad (z-w) * k := by
  have ht := stretch_add h (z-w) w
  rw [sub_add_cancel] at ht
  rw [ht,add_sub_cancel_right,rad,stretch_val h hk,h,← Nat.sub_mul,rad]
  exact min_mul_mul_right _ _ k

end AH.Sweep.Beacon
