module

public import Pairing.SpaceRange
public import Pairing.TimeRange
public import Pairing.BeaconLaw
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The explicit observation layout on a torus with time split into equal bands -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Sweep.Beacon
open Wire Spectral

variable {n m l k : ℕ}

variable {X I : Type} [AddCommGroup X] [Fintype I] {δ : I → X} (g : Grid δ (side l))

abbrev Label (m : ℕ) (X : Type) := Coord m × X

def length (z w : Label m X) := separation g z.2 w.2 + rad (z.1-w.1)

def lamp (k : ℕ) (b : ℝ) (z : Label m X) (v : Node n X) :=
  16 * Real.log b * ((separation g z.2 v.2:ℝ) + period k z.1 v.1)

theorem separation_swap (x y : X) : separation g x y = separation g y x := by
  exact sum_congr rfl fun i _ => by
    rw [height,height,← neg_sub x y,map_neg,Pi.neg_apply,Jastrow.rad_neg]

theorem length_swap (z w : Label m X) : length g z w = length g w z := by
  rw [length,length,separation_swap g z.2 w.2,turn]

theorem length_zero (z : Label m X) : length g z z = 0 := by
  simp [length,separation_self,rad]

theorem length_triangle (u z w : Label m X) : length g u w ≤ length g u z + length g z w := by
  have hs : separation g u.2 w.2 ≤ separation g u.2 z.2 + separation g z.2 w.2 := by
    rw [separation,separation,separation,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have h : height g i (w.2-u.2) = height g i (z.2-u.2) + height g i (w.2-z.2) := by
      rw [show w.2-u.2 = z.2-u.2 + (w.2-z.2) by abel,height,map_add,Pi.add_apply]
      rfl
    rw [h]
    exact subadd _ _
  rw [length,length,length,add_add_add_comm (separation g u.2 z.2)]
  exact Nat.add_le_add hs (through u.1 z.1 w.1)

theorem length_sum [Fintype X] (hd : Fintype.card I ≤ 3) (z : Label m X) :
    ∑ w : Label m X, (1/2:ℝ)^length g z w ≤ 256 := by
  rw [Fintype.sum_prod_type]
  simp only [length,pow_add,← Finset.sum_mul,← Finset.mul_sum]
  have ht : ∑ t : Coord m, (1/2:ℝ)^rad (z.1-t) ≤ 4 := by
    exact (Equiv.sum_comp (Equiv.subLeft z.1) (fun i => (1/2:ℝ)^rad i)).le.trans (ring_total m)
  have hs := (space_sum g z.2).trans (pow_le_pow_right₀ (by norm_num) hd)
  exact (mul_le_mul hs ht (by positivity) (by norm_num)).trans_eq (by norm_num)

variable {b U β : ℝ} (h : side n = side m*k) (hk : 0 < k)
  (hb : 1 ≤ b) (ha : 128*(side m:ℝ)*Real.log b ≤ β*U)
include h hk hb ha

theorem lamp_smooth (z : Label m X) :
    Smooth δ (lamp (n := n) g k b z) (dt (side n)*β*U/4) (b^16) := by
  have hq := Real.log_nonneg hb
  constructor
  · intro t x
    simp only [lamp]
    rw [← mul_sub,add_sub_add_left_eq_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 16*Real.log b)]
    refine (mul_le_mul_of_nonneg_left (period_step hk t z.1) (by positivity)).trans ?_
    have hp : 0 < (side m:ℝ) := by unfold side; positivity
    rw [dt,h,Nat.cast_mul]
    field_simp
    linarith only [ha]
  intro t x j
  have h₁ : (separation g z.2 (near δ x j):ℝ) ≤ separation g z.2 x + 1 := by
    exact_mod_cast separation_near g z.2 x j
  simp only [lamp,Real.log_pow,Nat.cast_ofNat]
  nlinarith only [mul_le_mul_of_nonneg_left h₁ hq]

theorem layout : Layout δ Prod.snd (length (m := m) g) (fun z => band n k z.1) (side m) U β b := by
  have hq := Real.log_nonneg hb
  refine ⟨fun z => band_size h hk _,fun z => ⟨lamp g k b z,lamp_smooth g h hk hb ha z,?_,?_⟩⟩
  · intro t ht
    rw [lamp,separation_self,Nat.cast_zero,zero_add]
    exact mul_le_of_le_one_right (by positivity) (inner_time hk ht)
  intro w t ht
  simp only [length,Nat.cast_add,lamp,separation_swap g w.2 z.2,turn w.1 z.1]
  nlinarith only [mul_le_mul_of_nonneg_left (outer_time h hk ht z.1) hq]

end AH.Sweep.Beacon
