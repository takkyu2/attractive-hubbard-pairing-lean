module

public import Pairing.TorusPacking
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Polynomial summability of the spatial and temporal correction -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Sweep.Beacon
open Wire Spectral

variable {n m l k : ℕ}

def axis (r : ℕ) := 1 / ((r:ℝ)+1)^2
def tail8 (r : ℕ) := 1 / ((r:ℝ)+1)^8

theorem axis_pos (r : ℕ) : 0 < axis r := by unfold axis; positivity

theorem axis_total (n : ℕ) : ∑ i ∈ range n, axis i ≤ 2 - 2/((n:ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    apply (add_le_add_left ih _).trans
    rw [axis]
    field_simp
    linarith

theorem axis_ring (n : ℕ) : ∑ z : Coord n, axis (rad z) ≤ 4 := by
  have h : (∑ z : Coord n, axis z.val) ≤ 2 := by
    rw [← Equiv.sum_comp (zIndex n)]
    simp only [zIndex_val,Fin.sum_univ_eq_sum_range]
    exact (axis_total _).trans (sub_le_self _ (by positivity))
  have he : (∑ z : Coord n, axis (-z).val) ≤ 2 :=
    (Equiv.sum_comp (Equiv.neg (Coord n)) (fun z => axis z.val)).le.trans h
  apply le_trans _ ((le_of_eq sum_add_distrib).trans ((add_le_add h he).trans_eq
    (by norm_num : (2:ℝ)+2=4)))
  refine sum_le_sum fun z _ => ?_
  rcases le_total z.val (side n - z.val) with h|h
  · rw [rad,min_eq_left h]
    exact le_add_of_nonneg_right (axis_pos _).le
  by_cases hz : z = 0
  · subst z; norm_num [rad,axis]
  have : NeZero z := ⟨hz⟩
  rw [rad,min_eq_right h,ZMod.val_neg_of_ne_zero z]
  exact le_add_of_nonneg_left (axis_pos _).le

variable {I : Type} [Fintype I]

theorem by_axes (hd : Fintype.card I ≤ 3) (v : I → ℕ) (s : ℕ) :
    tail8 ((∑ i, v i) + s) ≤ (∏ i, axis (v i)) * axis s := by
  let r := (∑ i, v i)+s
  have h (i) : axis r ≤ axis (v i) := by
    have he : v i ≤ r := (single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      (Nat.le_add_right ..)
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity)
      (add_le_add_left (Nat.cast_le.mpr he) _) 2)
  have hs : axis r ≤ axis s := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) (add_le_add_left
      (Nat.cast_le.mpr (show s ≤ r from Nat.le_add_left ..)) _) 2)
  refine le_trans ?_ (mul_le_mul (prod_le_prod₀ (s := univ) (fun _ _ => (axis_pos r).le)
    (fun i _ => h i)) hs (axis_pos r).le (prod_nonneg fun _ _ => (axis_pos _).le))
  rw [prod_const,card_univ,← pow_succ]
  have he : tail8 r = axis r ^ 4 := by rw [tail8,axis,div_pow,one_pow,← pow_mul]
  rw [he]
  exact pow_le_pow_of_le_one (axis_pos r).le (div_le_self zero_le_one
    (one_le_pow₀ (by simp))) (by omega)

end AH.Sweep.Beacon
