module

public import Pairing.GridEnvelope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! # Summing a geometric profile on any periodic product -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Sweep.Beacon
open Wire Spectral

variable {n m l k : ℕ}

theorem half_series (m : ℕ) :
    (∑ i ∈ range m, (1/2:ℝ)^i) + 2*(1/2:ℝ)^m = 2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ,pow_succ]
    linarith

theorem ring_total (n : ℕ) : ∑ z : Coord n, (1/2:ℝ)^(rad z) ≤ 4 := by
  have h : (∑ z : Coord n, (1/2:ℝ)^z.val) ≤ 2 := by
    rw [← Equiv.sum_comp (zIndex n)]
    simp only [zIndex_val,Fin.sum_univ_eq_sum_range]
    linarith only [half_series (side n),show 0 < (1/2:ℝ)^(side n) from by positivity]
  have he : (∑ z : Coord n, (1/2:ℝ)^(-z).val) ≤ 2 :=
    (Equiv.sum_comp (Equiv.neg (Coord n)) (fun z => (1/2:ℝ)^z.val)).le.trans h
  apply le_trans _ ((le_of_eq sum_add_distrib).trans ((add_le_add h he).trans_eq
    (by norm_num : (2:ℝ)+2=4)))
  refine sum_le_sum fun z _ => ?_
  have hp (j : ℕ) : 0 ≤ (1/2:ℝ)^j := by positivity
  rcases le_total z.val (side n - z.val) with h|h
  · rw [rad,min_eq_left h]
    exact le_add_of_nonneg_right (hp _)
  by_cases hz : z = 0
  · subst z; simp [rad]
  have : NeZero z := ⟨hz⟩
  rw [rad,min_eq_right h,ZMod.val_neg_of_ne_zero z]
  exact le_add_of_nonneg_left (hp _)


variable {X I : Type} [AddCommGroup X] [Fintype I] {δ : I → X} (g : Grid δ (side l))

def separation (x y : X) := ∑ i, rad (height g i (y-x))

theorem separation_self (x : X) : separation g x x = 0 := by
  simp [separation,height,rad]

theorem separation_step (x y : X) (i : I) :
    separation g x (y+δ i) ≤ separation g x y + 1 ∧
    separation g x y ≤ separation g x (y+δ i) + 1 := by
  have hh (z : X) :
      separation g x z = rad (height g i (z-x)) + ∑ j ∈ univ.erase i,
        rad (height g j (z-x)) := (add_sum_erase _ _ (mem_univ i)).symm
  have he : (∑ j ∈ univ.erase i, rad (height g j (y-x+δ i))) =
      ∑ j ∈ univ.erase i, rad (height g j (y-x)) := by
    exact sum_congr rfl fun j hj => by
      rw [height_edge,ite_eq_right (Ne.symm (mem_erase.mp hj).1),add_zero]
  rw [hh y,hh (y+δ i),show y+δ i-x = y-x+δ i by abel,he,height_edge,ite_eq_left rfl]
  have hx := Planar.rad_step (height g i (y-x))
  omega

theorem separation_near (x y : X) (j : Dir I) :
    separation g x (near δ y j) ≤ separation g x y + 1 := by
  rcases j with ⟨i,b⟩
  cases b
  · exact (separation_step g x y i).1
  have h := (separation_step g x (y + -δ i) i).2
  rw [add_assoc,neg_add_cancel,add_zero] at h
  exact h

theorem space_sum [Fintype X] (x : X) :
    ∑ y, (1/2:ℝ)^separation g x y ≤ 4^Fintype.card I := by
  let e := g.lay.toEquiv.trans (Equiv.addRight x)
  have hv (k : Torus I (side l)) : (1/2:ℝ)^separation g x (e k) =
      ∏ i, (1/2:ℝ)^rad (k i) := by
    rw [separation,← prod_pow_eq_pow_sum]
    simp [height,e]
  have he : (∏ _i : I, ∑ z : Coord l, (1/2:ℝ)^rad z) =
      ∑ k : Torus I (side l), ∏ i : I, (1/2:ℝ)^rad (k i) :=
    Fintype.prod_sum (κ := fun _ : I => Coord l) (fun _ z => (1/2:ℝ)^rad z)
  rw [← Equiv.sum_comp e]
  simp_rw [hv]
  rw [← he,prod_const,card_univ]
  exact pow_le_pow_left₀ (by positivity) (ring_total l) _

end AH.Sweep.Beacon
