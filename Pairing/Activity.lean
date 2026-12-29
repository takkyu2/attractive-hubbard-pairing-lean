module

public import Pairing.LocalCross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Activity and total rates of visible jumps -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census
open GibbsTrace Wire

variable {X I J : Type} [Fintype X] [Fintype J] [AddCommGroup X] [Fintype I] (e : J ↪ X)
  (δ : I → X) (z w : Fock J)

def allowed (s : Bool) (a : Arc X I) : ℝ :=
  if z ≠ w ∧ agrees e z w s (dst δ a) (src δ a) then 1 else 0

def moves := ∑ a, (allowed e δ z w false a + allowed e δ z w true a)

omit [Fintype X] [Fintype I] in
theorem allowed_nn (s : Bool) (a : Arc X I) : 0 ≤ allowed e δ z w s a := by
  unfold allowed; split <;> norm_num

theorem moves_nn : 0 ≤ moves e δ z w :=
  sum_nonneg (fun _ _ => add_nonneg (allowed_nn ..) (allowed_nn ..))

theorem no_move (hz : odd z = ∅) (hw : odd w = ∅) : moves e δ z w = 0 := by
  have he (s a) : allowed e δ z w s a = 0 :=
    ite_eq_right (fun h => defect e h.2 h.1 hz hw)
  simp [moves,he]

omit [Fintype I] in
theorem crossing_bound (h : z ≠ w) (s : Bool) (a : Arc X I) :
    Bound (select e z * hop s (dst δ a) (src δ a) * select e w) (allowed e δ z w s a) := by
  rw [allowed]
  split
  · exact ((select_bound e z).unit_mul (hop_bound ..)).unit_mul (select_bound ..)
  rename_i hn
  rw [of_not_not (fun k => hn ⟨h,crossing e k⟩)]
  simp [Bound]

theorem moves_bound (h : z ≠ w) :
    Bound (select e z * kinetic δ * select e w) (moves e δ z w) := by
  simp only [kinetic,moves,Finset.mul_sum,Finset.sum_mul,Matrix.mul_add,Matrix.add_mul]
  exact Bound.sum fun a _ => (crossing_bound e δ z w h false a).add (crossing_bound e δ z w h true a)

omit [Fintype X] [Fintype I] in
theorem allowed_sum (s : Bool) (a : Arc X I) :
    ∑ w, allowed e δ z w s a ≤ ∑ j, incidence δ (e j) a := by
  by_cases h : ∃ w, z ≠ w ∧ agrees e z w s (dst δ a) (src δ a)
  · obtain ⟨v,hn,hv⟩ := h
    rw [sum_eq_single_of_mem v (mem_univ _)]
    · obtain ⟨j,hj⟩ := must_change e hv hn
      apply le_trans _ (single_le_sum (fun k _ => incidence_nn δ (e k) a) (mem_univ j))
      rw [allowed,ite_eq_left (And.intro hn hv),incidence]
      unfold pin at hj
      split_ifs at * <;> first | contradiction | norm_num
    intro w _ hne
    exact ite_eq_right (fun h => hne (matches_unique e h.2 hv))
  have he (w) : allowed e δ z w s a = 0 := ite_eq_right (fun h' => h ⟨w,h'⟩)
  simp only [he,sum_const_zero]
  exact sum_nonneg fun j _ => incidence_nn ..

theorem moves_sum : ∑ w, moves e δ z w ≤ 8 * Fintype.card I * Fintype.card J := by
  unfold moves
  rw [sum_comm]
  have hh := sum_le_sum (s := univ) fun a _ =>
    add_le_add (allowed_sum e δ z false a) (allowed_sum e δ z true a)
  simp only [sum_add_distrib] at *
  apply hh.trans
  rw [sum_comm]
  simp only [incidence_mass,sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

end AH.Census
