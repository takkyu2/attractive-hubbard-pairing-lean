module

public import Pairing.GroupEvents
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Certificate for jumps, jumps from one defect to another, and defect time -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group
open Records

variable {J C : Type} [Fintype J] (F : J → C) (c : C) {n : ℕ} (S : Finset (Coord n))
  {a g : ℝ} (z : State J n) {k : Coord n → ℝ}

def changes := S.filter (fun i => ¬ equal F c (z (i-1)) (z i))

def stray (i : Coord n) := ¬ calm F c (z (i-1)) ∧ ¬ calm F c (z i)

theorem dominates (hg : 1 ≤ g) (hk : ∀ i, 1 ≤ k i)
    (T : Finset (Coord n)) (ht : T ⊆ changes F c S z) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ T, (stray F c z i → r ≤ g) ∧ (¬stray F c z i → r ≤ k i)) :
    Real.exp (area F c S a z) * r^T.card ≤ portion F c S a g z k := by
  have hs : T ⊆ S := ht.trans (filter_subset ..)
  rw [portion,← prod_const,← inter_eq_right.mpr hs,← prod_ite_mem]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply prod_le_prod₀
  · intro i _
    split <;> positivity
  intro i _
  by_cases hi : i ∈ T
  · rw [ite_eq_left hi,field,ite_eq_right (mem_filter.mp (ht hi)).2]
    split
    · exact (h i hi).2 (by unfold stray; tauto)
    exact (h i hi).1 (by unfold stray; tauto)
  rw [ite_eq_right hi,field]
  split_ifs <;> first | exact hg | exact hk _ | exact le_rfl

theorem certificate (ha : 0 ≤ a) (hg : 1 ≤ g) (hk : ∀ i, 1 ≤ k i)
    (T : Finset (Coord n)) (ht : T ⊆ changes F c S z) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ T, (stray F c z i → r ≤ g) ∧ (¬stray F c z i → r ≤ k i)) :
    r^T.card ≤ portion F c S a g z k := by
  exact (le_mul_of_one_le_left (by positivity)
    (Real.one_le_exp_iff.mpr (area_pos F c S z ha))).trans
    (dominates F c S z hg hk T ht hr h)

theorem area_le (hg : 1 ≤ g) (hk : ∀ i, 1 ≤ k i) :
    Real.exp (area F c S a z) ≤ portion F c S a g z k := by
  simpa using dominates F c S z hg hk ∅ (empty_subset _) zero_le_one (by simp)

end AH.Census.Group
