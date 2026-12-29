module

public import Pairing.SparseRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Moving a diagonal cofactor through one free row and one free column -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Wick.Clock
open GibbsTrace Matrix

variable {n : ℕ} {X : Type} [Fintype X] {r s : Fin (n+1)}

theorem adjugate_slide (M : SqR (Grid n X)) (x y : X) (h : r ≠ s)
    (hr : ∀ k, M (r,x) k = (if (r,x) = k then 1 else 0) - (if (s,x) = k then 1 else 0))
    (hc : ∀ k, M k (s,y) = (if k = (s,y) then 1 else 0) - (if k = (r,y) then 1 else 0)) :
    M.adjugate (s,x) (s,y) = M.adjugate (r,x) (r,y) := by
  have he : (r,x) ≠ (s,y) := fun e => h (congrArg Prod.fst e)
  have ha : (M * M.adjugate) (r,x) (s,y) = 0 := by
    rw [mul_adjugate,Matrix.smul_apply,Matrix.one_apply_ne he,smul_zero]
  have hb : (M.adjugate * M) (r,x) (s,y) = 0 := by
    rw [adjugate_mul,Matrix.smul_apply,Matrix.one_apply_ne he,smul_zero]
  simp only [Matrix.mul_apply,hr,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,
    sum_ite_eq,mem_univ,ite_true] at ha
  simp only [Matrix.mul_apply,hc,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,
    sum_ite_eq',mem_univ,ite_true] at hb
  exact (sub_eq_zero.mp ha).symm.trans (sub_eq_zero.mp hb)

omit [Fintype X] in
theorem free_before (h : r.val+1 = s.val) (x : X) (k : Grid n X) :
    free n X (r,x) k = (if (r,x) = k then 1 else 0) - (if (s,x) = k then 1 else 0) := by
  obtain ⟨j,y⟩ := k
  have ht : r ≠ Fin.last n := fun he => by rw [he,Fin.val_last] at h; omega
  by_cases hy : x = y
  · subst y
    simp [free_entry,diff,Matrix.one_apply,step,turn,h,ht,Fin.val_inj]
  simp [free_entry,hy]

omit [Fintype X] in
theorem free_after (h : r.val+1 = s.val) (y : X) (k : Grid n X) :
    free n X k (s,y) = (if k = (s,y) then 1 else 0) - (if k = (r,y) then 1 else 0) := by
  obtain ⟨j,x⟩ := k
  have ht : s ≠ 0 := fun he => by rw [he,Fin.val_zero] at h; omega
  by_cases hy : x = y
  · subst y
    simp [free_entry,diff,Matrix.one_apply,step,turn,← h,ht,Fin.val_inj]
  simp [free_entry,hy]

end AH.Wick.Clock
