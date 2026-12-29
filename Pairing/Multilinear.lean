module

public import Pairing.SelectedRows
import Mathlib.Tactic.Ring

/-! # Extending principal minors to simultaneous perturbations -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  (P T : Fin n → GibbsTrace.SqR ι) (a b : Fin n → ℝ)

def linearWord : Fin n → GibbsTrace.SqR ι :=
  fun i => a i • P i + b i • T i

theorem word_row (i : Fin n) :
    ordered (linearWord P T a b) =
      a i • ordered (linearWord P T (Function.update a i 1) (Function.update b i 0)) +
      b i • ordered (linearWord P T (Function.update a i 0) (Function.update b i 1)) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [ordered,linearWord,List.ofFn_succ,List.prod_cons,Function.update_self,
        Function.update_of_ne (Fin.succ_ne_zero _),one_smul,zero_smul,add_zero,zero_add,
        Matrix.add_mul,Matrix.smul_mul]
    have hu (f : Fin (n+1) → ℝ) (r : ℝ) (k : Fin n) :
        Function.update f j.succ r k.succ = Function.update (fun l => f l.succ) j r k := by
      by_cases h : k = j <;> simp [h]
    simp only [ordered,linearWord,List.ofFn_succ,List.prod_cons,
      Function.update_of_ne (Fin.succ_ne_zero j).symm,hu]
    have he := ih (fun l => P l.succ) (fun l => T l.succ) (fun l => a l.succ) (fun l => b l.succ) j
    unfold ordered linearWord at he
    rw [he,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul]

section
variable (K : Matrix (Fin n) (Fin n) ℝ) (Z : ℝ)
  (h : ∀ S : Finset (Fin n),
    (ordered (fun i => if i ∈ S then T i else P i)).trace =
      Z * (K.submatrix (selection S) (selection S)).det)
include h

theorem expand (D : Finset (Fin n))
    (hd : ∀ i ∉ D, (a i = 1 ∧ b i = 0) ∨ (a i = 0 ∧ b i = 1)) :
    (ordered (linearWord P T a b)).trace = Z * (pencil K a b).det := by
  induction D using Finset.induction_on generalizing a b with
  | empty =>
    let S := univ.filter (fun i => b i = 1)
    have he (i : Fin n) : i ∈ S ↔ b i = 1 := by simp [S]
    have ha : a = picked S 0 1 := by
      funext i
      rcases hd i (notMem_empty _) with ⟨ha,hb⟩|⟨ha,hb⟩ <;> simp [picked,he,ha,hb]
    have hb : b = picked S 1 0 := by
      funext i
      rcases hd i (notMem_empty _) with ⟨_,hb⟩|⟨_,hb⟩ <;> simp [picked,he,hb]
    rw [ha,hb,selected_pencil,selected_det,← h]
    have h₀ : linearWord P T (picked S 0 1) (picked S 1 0) =
        (fun i => if i ∈ S then T i else P i) := by
      funext i
      by_cases hi : i ∈ S <;> simp [picked,linearWord,hi]
    rw [h₀]
  | @insert i D hi ih =>
    have hf (x y : ℝ) (hxy : (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1)) :=
      ih (Function.update a i x) (Function.update b i y) (by
        intro j hj
        by_cases e : j = i
        · subst j; simpa using hxy
        simpa [e] using hd j (by simp [hj,e]))
    rw [word_row P T a b i,det_row K a b i,trace_add,trace_smul,trace_smul,
      hf 1 0 (.inl ⟨rfl,rfl⟩),hf 0 1 (.inr ⟨rfl,rfl⟩),smul_eq_mul,smul_eq_mul]
    ring

theorem multi :
    (ordered (linearWord P T a b)).trace = Z * (pencil K a b).det :=
  expand P T a b K Z h univ (fun i hi => False.elim (hi (mem_univ i)))

end
end AH.Wick
