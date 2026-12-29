module

public import Pairing.DisjointRegions
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Charge a whole observation region only when it contains an unmatched site -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Group

variable {J C : Type} [Fintype J] (F : J → C) (z : Fock J) {g : ℝ} {M : ℕ}

def width (M : ℕ) := ∀ c, (univ.filter (fun j => F j = c)).card ≤ M

theorem witness (c : C) (h : ¬ calm F c z) : ∃ j ∈ odd z, F j = c := by
  unfold calm at h
  push Not at h
  obtain ⟨j,hj,hd⟩ := h
  refine ⟨j,mem_filter.mpr ⟨mem_univ j,?_⟩,hj⟩
  intro he
  exact hd (by simp [diffAt,he])

theorem volume (hm : width F M) :
    (∑ j, if calm F (F j) z then (0:ℝ) else 1) ≤ M * ((odd z).card:ℝ) := by
  have he (j : J) : (if calm F (F j) z then (0:ℝ) else 1) ≤
      ∑ i ∈ odd z, if F j = F i then (1:ℝ) else 0 := by
    have hn (i : J) : 0 ≤ if F j = F i then (1:ℝ) else 0 := by split <;> norm_num
    split
    · exact sum_nonneg (fun i _ => hn i)
    rename_i h
    obtain ⟨i,hi,hq⟩ := witness F z (F j) h
    exact (le_of_eq (ite_eq_left hq.symm).symm).trans (single_le_sum (fun i _ => hn i) hi)
  apply le_trans (sum_le_sum (s := univ) (fun j _ => he j))
  rw [sum_comm,mul_comm,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hm (F i)

theorem bill_sum (hm : width F M) (hg : 0 < g) (k : C → ℝ) :
    ∑ j, localBill F (F j) z g k ≤ (∑ j, (k (F j))^2)/g + M*(odd z).card*g := by
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_right (volume F z hm) hg.le))
  rw [Finset.sum_div,Finset.sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  unfold localBill
  split
  · simp
  rw [one_mul]
  exact le_add_of_nonneg_left (by positivity)

end AH.Census.Group
