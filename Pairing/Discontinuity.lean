module

public import Pairing.TimeMatrix
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! # The jump of a fermion field at an arbitrary cut in cyclic order -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick
open GibbsTrace

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem replace_mix (T : Fin n → SqR ι) (i : Fin n) (P Q : SqR ι) (a b : ℝ) :
    replace T i (a • P + b • Q) = a • replace T i P + b • replace T i Q := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [replace,ordered,List.ofFn_succ,Matrix.add_mul]
    simp only [replace,ordered,List.ofFn_succ,List.prod_cons,(Fin.succ_ne_zero j).symm,
      ↓reduceIte,Fin.succ_inj]
    have he := ih (fun k => T k.succ) j
    unfold replace ordered at he
    rw [he,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul]

theorem replace_smul (T : Fin n → SqR ι) (i : Fin n) (P : SqR ι) (a : ℝ) :
    replace T i (a • P) = a • replace T i P := by
  simpa only [zero_smul,add_zero] using replace_mix T i P P a 0

theorem replace_self (T : Fin n → SqR ι) (i : Fin n) : replace T i (T i) = ordered T := by
  unfold replace
  congr 1
  funext j
  split <;> simp [*]

def singleGrade (i m : Fin n) := grade {i} m

theorem before_single (i m : Fin n) : before (singleGrade i) m = epsilon m i := by
  unfold before
  rw [Finset.prod_eq_single i]
  · simp only [singleGrade,grade,mem_singleton,ite_true,epsilon]
    split <;> split <;> first | rfl | omega
  · intro k _ hk
    simp [singleGrade,grade,hk]
  simp

theorem before_double (i j m : Fin n) :
    before (fun k => singleGrade i k * singleGrade j k) m = epsilon m i * epsilon m j := by
  rw [← before_single,← before_single,before,before,before,← Finset.prod_mul_distrib]
  exact prod_congr rfl fun k _ => by split <;> simp

theorem single_cross (i j : Fin n) :
    epsilon j i * singleGrade i j = -epsilon i j := by
  simp only [singleGrade,grade,mem_singleton,epsilon]
  split_ifs <;> first | norm_num1; done | omega

theorem jump_rule (F : SqR ι) (T : Fin n → SqR ι) (i j : Fin n) :
    ∑ m, epsilon m j * epsilon m i *
      (replace T m (F*T m - singleGrade i m • (T m*F))).trace =
    2 * epsilon i j * (replace T j (T j*F)).trace := by
  have hr := cycle_rule F T (fun m => singleGrade i m * singleGrade j m)
    (by rw [prod_mul_distrib]; simp only [singleGrade,grade_total,card_singleton,pow_one,
      neg_mul_neg,one_mul])
  let E (m : Fin n) := F*T m - singleGrade i m • (T m*F)
  have h (m : Fin n) :
      before (fun m => singleGrade i m * singleGrade j m) m *
      (replace T m (F*T m - (singleGrade i m * singleGrade j m) • (T m*F))).trace =
      epsilon m j * epsilon m i * (replace T m (E m)).trace -
        (if m = j then 2 * epsilon i j * (replace T j (T j*F)).trace else 0) := by
    rw [before_double,mul_comm (epsilon m i)]
    by_cases e : m = j
    · subst m
      have h₂ : F*T j - (singleGrade i j * singleGrade j j) • (T j*F) =
          (1:ℝ) • E j + (2 * singleGrade i j) • (T j*F) := by
        rw [show singleGrade j j = -1 by simp [singleGrade,grade]]
        unfold E
        module
      rw [h₂,replace_mix,trace_add,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,
        ite_eq_left rfl,show epsilon j j = 1 by simp [epsilon],← neg_neg (epsilon i j),
        ← single_cross i j]
      ring
    rw [ite_eq_right e,sub_zero,show singleGrade j m = 1 by simp [singleGrade,grade,e],mul_one]
  simp_rw [h] at hr
  rw [sum_sub_distrib,Finset.sum_ite_eq',ite_eq_left (mem_univ j)] at hr
  exact sub_eq_zero.mp hr

end AH.Wick
