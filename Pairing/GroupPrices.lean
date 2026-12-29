module

public import Pairing.DisjointRegions
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The tilted row sum of local hop rates -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group

variable {J X I C : Type} [Fintype C] [Fintype J] [Fintype X] [Fintype I] [AddCommGroup X]
  (e : J ↪ X) (δ : I → X) (F : J → C) (z w : Fock J)
  {g : ℝ} {k : C → ℝ} (hg : 0 < g) (hk : ∀ c, 0 < k c)

omit [Fintype J] in
include hg hk in
theorem weight_pos : 0 < weight F z g k := by
  apply prod_pos
  intro c _
  unfold level; split
  · exact one_pos
  exact div_pos (hk c) hg

omit [Fintype J] in
include hg hk in
theorem charge_pos : 0 < charge F z w g k := by
  apply prod_pos
  intro c _
  unfold field; split_ifs <;> simp [hg,hk]

omit [Fintype J] in
theorem charge_self (g : ℝ) (k : C → ℝ) : charge F z z g k = 1 := by
  simp [charge,field,equal]

omit [Fintype J] in
theorem charge_rev (g : ℝ) (k : C → ℝ) : charge F z w g k = charge F w z g k := by
  apply prod_congr rfl
  intro c _
  have he : equal F c z w ↔ equal F c w z :=
    ⟨fun h j hj => (h j hj).symm,fun h j hj => (h j hj).symm⟩
  simp only [field,he,or_comm (a := calm F c z)]

omit [Fintype C] [Fintype J] in
include hg in
theorem local_nn (c : C) (k : C → ℝ) : 0 ≤ localBill F c z g k := by
  unfold localBill; split <;> positivity

variable {F}

omit [Fintype X] [Fintype I] in
include hg hk in
theorem one_arc (ha : apart e δ F) (s : Bool) (a : Arc X I) :
    ∑ w, allowed e δ z w s a * (charge F z w g k * weight F w g k) ≤
      (∑ j, incidence δ (e j) a * localBill F (F j) z g k) * weight F z g k := by
  have hn (j : J) := mul_nonneg (incidence_nn δ (e j) a) (local_nn F z hg (F j) k)
  have hz := (weight_pos F z hg hk).le
  by_cases h : ∃ w, z ≠ w ∧ agrees e z w s (dst δ a) (src δ a)
  · obtain ⟨v,hv,he⟩ := h
    rw [sum_eq_single_of_mem v (mem_univ _)]
    · obtain ⟨j,hj,hr⟩ := exact_rate e δ ha he hv hg k
      rw [allowed,ite_eq_left (And.intro hv he),one_mul,hr]
      apply mul_le_mul_of_nonneg_right _ hz
      exact (le_mul_of_one_le_left (local_nn F z hg (F j) k) (touch_rate δ hj)).trans
        (single_le_sum (fun j _ => hn j) (mem_univ j))
    intro w _ hne
    have ht : allowed e δ z w s a = 0 := ite_eq_right (fun h => hne (matches_unique e h.2 he))
    rw [ht,zero_mul]
  have he (w) : allowed e δ z w s a = 0 := ite_eq_right (fun h' => h ⟨w,h'⟩)
  simp only [he,zero_mul,sum_const_zero]
  exact mul_nonneg (sum_nonneg fun j _ => hn j) hz

include hg hk in
theorem row_jump (ha : apart e δ F) :
    ∑ w, moves e δ z w * (charge F z w g k * weight F w g k) ≤
    8*Fintype.card I * (∑ j, localBill F (F j) z g k) * weight F z g k := by
  have he := sum_le_sum (s := univ) fun a _ =>
    add_le_add (one_arc e δ z hg hk ha false a) (one_arc e δ z hg hk ha true a)
  unfold moves
  simp_rw [Finset.sum_mul]
  rw [sum_comm]
  apply le_trans _ (he.trans ?_)
  · simp only [add_mul,sum_add_distrib,le_refl]
  rw [sum_add_distrib,← Finset.sum_mul,sum_comm]
  simp only [← Finset.sum_mul,incidence_mass,← Finset.mul_sum]
  exact le_of_eq (by ring)

end AH.Census.Group
