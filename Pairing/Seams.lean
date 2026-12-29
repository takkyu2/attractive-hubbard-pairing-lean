module

public import Pairing.SpinField
public import Pairing.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! # Two distant cuts on either parity of a periodic grid -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Wire
open Spectral Planar

variable {n : ℕ} {X I : Type} [AddCommGroup X] {δ : I → X}
  (g : Grid δ (side n)) (i : I)

def height (x : X) : Coord n := g.lay.symm x i

theorem height_edge (x : X) (j : I) :
    height g i (x+δ j) = height g i x + if j = i then 1 else 0 := by
  rw [height,height,map_add,Pi.add_apply,← g.along,g.lay.symm_apply_apply]
  simp [axis,eq_comm]

def seam (a : Coord n) (x : X) : ℝ := if height g i x = a then side n else 0
def ramp (a : Coord n) (x : X) : ℝ := ((height g i x - a - 1).val : ℝ)
def latitude (x : X) : ℝ := rad (height g i x) * Real.log 2

theorem seam_nn (a : Coord n) (x : X) : 0 ≤ seam g i a x := by
  unfold seam
  split <;> positivity

theorem seam_axial (a : Coord n) : axial δ i (ramp g i a) (1-seam g i a) := by
  constructor
  · intro x
    let z := height g i x - a - 1
    have h : z.val + 1 = side n ↔ height g i x = a := by
      have h1 : z + 1 = 0 ↔ height g i x = a := by simp [z,sub_eq_zero]
      rw [← h1]
      constructor
      · intro he
        have hz : (z+1).val = 0 := by rw [plus_one_val,ite_eq_left he]
        exact (ZMod.natCast_zmod_val (z+1)).symm.trans (by rw [hz,Nat.cast_zero])
      intro he
      have hz := congrArg ZMod.val he
      rw [plus_one_val,ZMod.val_zero] at hz
      split at hz <;> omega
    simp only [ramp,seam,Pi.sub_apply,Pi.one_apply,height_edge,ite_true,
      show height g i x + 1 - a - 1 = z+1 by unfold z; abel]
    rw [plus_one_val]
    by_cases he : z.val + 1 = side n
    · rw [ite_eq_left he,ite_eq_left (h.mp he)]
      change (0:ℕ) - (z.val:ℝ) = _
      have he' : (z.val:ℝ) + 1 = (side n:ℝ) := by exact_mod_cast he
      rw [Nat.cast_zero]
      linarith only [he']
    rw [ite_eq_right he,ite_eq_right (mt h.mpr he)]
    change ((↑(z.val+1):ℝ) - z.val) = _
    push_cast
    ring
  intro x j hj
  rw [ramp,ramp,height_edge,ite_eq_right hj,add_zero]

theorem lat_edge (x : X) (j : I) :
    |latitude g i (x+δ j) - latitude g i x| ≤ Real.log 2 := by
  have h0 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  rw [latitude,latitude,height_edge]
  split
  · have h1 : (rad (height g i x + 1) : ℝ) ≤ rad (height g i x) + 1 :=
      by exact_mod_cast (rad_step (height g i x)).1
    have h2 : (rad (height g i x) : ℝ) ≤ rad (height g i x+1) + 1 :=
      by exact_mod_cast (rad_step (height g i x)).2
    rw [abs_le]
    constructor <;> linarith only [mul_le_mul_of_nonneg_right h1 h0,mul_le_mul_of_nonneg_right h2 h0]
  rw [add_zero,sub_self,abs_zero]
  exact h0

theorem lat_smooth (x : X) (j : Dir I) :
    latitude g i (near δ x j) - latitude g i x ≤ Real.log 2 := by
  rcases j with ⟨j,b⟩
  cases b
  · exact (abs_le.mp (lat_edge g i x j)).2
  have he := (abs_le.mp (lat_edge g i (x + -δ j) j)).1
  rw [add_assoc,neg_add_cancel,add_zero] at he
  change latitude g i (x + -δ j) - latitude g i x ≤ _
  linarith only [he]

def antipode (n : ℕ) : Coord n := ↑(side n / 2)
theorem antipode_val (n : ℕ) : (antipode n).val = side n / 2 :=
  ZMod.val_natCast_of_lt (by unfold side; omega)

theorem disjoint : seam g i 0 * seam g i (antipode n) = 0 := by
  have hn : antipode n ≠ 0 := by
    intro he
    have := antipode_val n
    rw [he,ZMod.val_zero] at this
    unfold side at this
    omega
  funext x
  simp only [Pi.mul_apply,seam,Pi.zero_apply]
  split_ifs <;> simp_all

def sepCost (n : ℕ) := ((side n:ℝ)/2 - 3) * Real.log 2

theorem separate {x y : X} (hx : seam g i (antipode n) x ≠ 0) (hy : seam g i 0 y ≠ 0)
    (a : X) (ha : a = x ∨ a = x + δ i) (b : X) (hb : b = y ∨ b = y + δ i) :
    latitude g i b - latitude g i a ≤ -sepCost n := by
  have hu : height g i x = antipode n := by by_contra h; exact hx (ite_eq_right h)
  have hv : height g i y = 0 := by by_contra h; exact hy (ite_eq_right h)
  have h0 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have h1 : 0 = latitude g i y := by simp [latitude,hv,rad]
  have h2 : ((side n:ℝ)/2-1) * Real.log 2 ≤ latitude g i x := by
    rw [latitude,hu]
    apply mul_le_mul_of_nonneg_right _ h0
    have e : side n ≤ 2*rad (antipode n) + 2 := by rw [rad,antipode_val]; omega
    have e' : (side n:ℝ) ≤ 2*rad (antipode n) + 2 := by exact_mod_cast e
    linarith only [e']
  have ea := (abs_le.mp (lat_edge g i x i)).1
  have eb := (abs_le.mp (lat_edge g i y i)).2
  unfold sepCost
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> linarith only [ea,eb,h0,h1,h2]

end AH.Wire
