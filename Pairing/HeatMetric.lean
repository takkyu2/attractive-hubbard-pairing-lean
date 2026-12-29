module

public import Pairing.HeatLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! # Periodic lattice distance, addition and coordinate reduction -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group.Heat
open Records Sweep Wick.Clock Sweep.Panel Spectral

open scoped ComplexConjugate

variable {X I B : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  {L : ℕ} [NeZero L] (g : Grid δ L) {ξ : I → ℝ} {t : ℝ}


theorem nearest (z : ZMod L) : ∃ a : ℤ, (a : ZMod L) = z ∧ a.natAbs = Spectral.dist z := by
  unfold Spectral.dist
  rcases le_total z.val (L-z.val) with h|h
  · refine ⟨z.val,?_⟩
    constructor
    · rw [Int.cast_natCast,ZMod.natCast_zmod_val]
    rw [Int.natAbs_natCast,min_eq_left h]
  refine ⟨-((L-z.val:ℕ):ℤ),?_⟩
  constructor
  · rw [Int.cast_neg,Int.cast_natCast,Nat.cast_sub z.val_lt.le,
      ZMod.natCast_self,ZMod.natCast_zmod_val,zero_sub,neg_neg]
  simp [min_eq_right h]

theorem dist_plus (z w : ZMod L) :
    Spectral.dist (z+w) ≤ Spectral.dist z + Spectral.dist w := by
  obtain ⟨a,rfl,ha⟩ := nearest z
  obtain ⟨b,rfl,hb⟩ := nearest w
  rw [← ha,← hb,← Int.cast_add]
  exact (int_dist (a+b)).trans (Int.natAbs_add_le _ _)

theorem dist_flip (z : ZMod L) : Spectral.dist (-z) = Spectral.dist z := by
  by_cases h : z = 0
  · simp [h]
  have : NeZero z := ⟨h⟩
  unfold Spectral.dist
  rw [ZMod.val_neg_of_ne_zero z,Nat.sub_sub_self z.val_lt.le,min_comm]

theorem miles_neg (x : X) : mileage g (-x) = mileage g x := by
  simp only [mileage,map_neg,Pi.neg_apply,dist_flip]

omit [NeZero L] in
theorem miles_self : mileage g 0 = 0 := by simp [mileage,Spectral.dist]

theorem miles_comm (x z : X) : mileage g (x-z) = mileage g (z-x) := by
  rw [← neg_sub z x,miles_neg]

theorem miles_plus (x z : X) : mileage g (x+z) ≤ mileage g x + mileage g z := by
  simp only [mileage,map_add,Pi.add_apply,← sum_add_distrib]
  exact sum_le_sum fun _ _ => dist_plus ..

theorem miles_triangle (x y z : X) :
    mileage g (x-z) ≤ mileage g (x-y) + mileage g (y-z) := by
  simpa only [sub_add_sub_cancel] using miles_plus g (x-y) (y-z)

theorem miles_delta (x z : X) : mileage g x ≤ mileage g (x-z) + mileage g z := by
  simpa only [sub_add_cancel] using miles_plus g (x-z) z

end AH.Census.Group.Heat
