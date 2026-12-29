module

public import Pairing.Seams
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Sum a product of spin-decay envelopes on the periodic grid. -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Wire.Flip
open Spectral

def decay (j : ℕ) := Real.exp (-(2*(j:ℝ)*Real.log 2))

theorem series (m : ℕ) : (∑ i ∈ range m, decay i) + 2*decay m ≤ 2 := by
  induction m with
  | zero => norm_num [decay]
  | succ m ih =>
    have he : decay (m+1) = decay m * (1/4) := by
      unfold decay
      rw [Nat.cast_add,Nat.cast_one,show -(2*((m:ℝ)+1)*Real.log 2) =
        -(2*m*Real.log 2)+(-(Real.log 2)+ -Real.log 2) by ring,Real.exp_add,Real.exp_add,
        Real.exp_neg (Real.log 2),Real.exp_log (by norm_num : (0:ℝ)<2)]
      ring
    rw [sum_range_succ,he]
    linarith only [ih,show 0 < decay m from Real.exp_pos _]

theorem cycle_decay (n : ℕ) : ∑ z : Coord n, decay (rad z) ≤ 4 := by
  have h : (∑ z : Coord n, decay z.val) ≤ 2 := by
    rw [← Equiv.sum_comp (zIndex n)]
    simp only [zIndex_val,Fin.sum_univ_eq_sum_range]
    linarith only [series (side n),show 0 < decay (side n) from Real.exp_pos _]
  have he : (∑ z : Coord n, decay (-z).val) ≤ 2 :=
    (Equiv.sum_comp (Equiv.neg (Coord n)) (fun z => decay z.val)).le.trans h
  apply le_trans _ ((le_of_eq sum_add_distrib).trans ((add_le_add h he).trans_eq
    (by norm_num : (2:ℝ)+2=4)))
  refine sum_le_sum fun z _ => ?_
  have hp (j : ℕ) : 0 ≤ decay j := (Real.exp_pos _).le
  rcases le_total z.val (side n - z.val) with h|h
  · rw [rad,min_eq_left h]
    exact le_add_of_nonneg_right (hp _)
  by_cases hz : z = 0
  · subst z; simp [rad,decay]
  have : NeZero z := ⟨hz⟩
  rw [rad,min_eq_right h,ZMod.val_neg_of_ne_zero z]
  exact le_add_of_nonneg_left (hp _)

variable {n : ℕ} {X I : Type} [AddCommGroup X] [Fintype I] {δ : I → X}
  (g : Grid δ (side n)) (x : X)

def view (z : X) := -∑ i, latitude g i (z-x)

theorem rises (z : X) (j : I) :
    |view g x (z+δ j) - view g x z| ≤ Real.log 2 := by
  rw [view,view,neg_sub_neg,← sum_sub_distrib,show z+δ j-x = z-x+δ j by abel,
    sum_eq_single_of_mem j (mem_univ _)]
  · rw [abs_sub_comm]
    exact lat_edge g j _ _
  intro i _ h
  rw [latitude,latitude,height_edge,ite_eq_right (Ne.symm h),add_zero,sub_self]

theorem lip (z : X) (j : Dir I) :
    view g x (near δ z j) - view g x z ≤ Real.log 2 := by
  rcases j with ⟨i,b⟩
  cases b
  · exact (abs_le.mp (rises g x z i)).2
  have he := (abs_le.mp (rises g x (z + -δ i) i)).1
  rw [add_assoc,neg_add_cancel,add_zero] at he
  change view g x (z + -δ i) - view g x z ≤ _
  linarith only [he]

theorem total [Fintype X] :
    ∑ y, Real.exp (2*(view g x y-view g x x)) ≤ 4^Fintype.card I := by
  let e := g.lay.toEquiv.trans (Equiv.addRight x)
  have hx : view g x x = 0 := by simp [view,latitude,height,rad]
  have hv (k : Torus I (side n)) : Real.exp (2*(view g x (e k) - view g x x)) =
      ∏ i, decay (rad (k i)) := by
    have h (i : I) : height g i (e k - x) = k i := by simp [height,e]
    rw [hx,sub_zero,view,mul_neg,Finset.mul_sum,← sum_neg_distrib,Real.exp_sum]
    simp only [latitude,h,decay,mul_assoc]
  have he : (∏ _i : I, ∑ z : Coord n, decay (rad z)) =
      ∑ k : Torus I (side n), ∏ i : I, decay (rad (k i)) :=
    Fintype.prod_sum (κ := fun _ : I => Coord n) (fun _ z => decay (rad z))
  rw [← Equiv.sum_comp e]
  simp_rw [hv]
  rw [← he,prod_const,card_univ]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => (Real.exp_pos _).le) (cycle_decay n) _

end AH.Wire.Flip
