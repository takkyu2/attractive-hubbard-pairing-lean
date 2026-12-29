module

public import Pairing.GateVariation
import Mathlib.Tactic.Ring

/-! # The antiperiodic first difference on a finite clock -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace

def step (n : ℕ) : SqR (Fin (n+1)) := Matrix.of fun i j =>
  if i.val + 1 = j.val then 1 else 0

def turn (n : ℕ) : SqR (Fin (n+1)) := Matrix.of fun i j =>
  if i = Fin.last n ∧ j = 0 then 1 else 0

def diff (n : ℕ) := 1 - step n + turn n
def primitive (n : ℕ) : SqR (Fin (n+1)) := Matrix.of fun i j => epsilon i j / 2

variable {n : ℕ}

theorem step_mul (A : SqR (Fin (n+1))) (i : Fin n) (j : Fin (n+1)) :
    (step n * A) i.castSucc j = A i.succ j := by
  have he (k : Fin (n+1)) : i.castSucc.val + 1 = k.val ↔ i.succ = k := by
    rw [Fin.ext_iff,Fin.val_succ,Fin.val_castSucc]
  simp only [Matrix.mul_apply,step,Matrix.of_apply,he]
  simp

theorem step_last (A : SqR (Fin (n+1))) (j : Fin (n+1)) :
    (step n * A) (Fin.last n) j = 0 := by
  simp [Matrix.mul_apply,step,fun k : Fin (n+1) => k.isLt.ne']

theorem mul_step (A : SqR (Fin (n+1))) (i : Fin (n+1)) (j : Fin n) :
    (A * step n) i j.succ = A i j.castSucc := by
  have he (k : Fin (n+1)) : k.val + 1 = j.succ.val ↔ k = j.castSucc := by
    rw [Fin.ext_iff,Fin.val_succ,Fin.val_castSucc,Nat.add_right_cancel_iff]
  simp only [Matrix.mul_apply,step,Matrix.of_apply,he]
  simp

theorem fundamental (n : ℕ) : diff n * primitive n = 1 := by
  rw [diff,Matrix.add_mul,Matrix.sub_mul,one_mul]
  ext i j
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp only [Matrix.add_apply,Matrix.sub_apply,step_last,sub_zero]
    have ht : (turn n * primitive n) (Fin.last n) j = primitive n 0 j := by
      simp [Matrix.mul_apply,turn]
    rw [ht]
    simp only [primitive,Matrix.of_apply,epsilon,Matrix.one_apply]
    have h0 : (0 : Fin (n+1)) ≤ j := Fin.zero_le _
    rw [ite_eq_left h0]
    have hl := Fin.le_last j
    split_ifs <;> norm_num1 <;> omega
  rw [Matrix.add_apply,Matrix.sub_apply,step_mul,
    show (turn n * primitive n) k.castSucc j = 0 by
      simp [Matrix.mul_apply,turn],add_zero]
  simp only [primitive,Matrix.of_apply,epsilon,Matrix.one_apply,Fin.le_def,Fin.ext_iff,
    Fin.val_succ,Fin.val_castSucc]
  split_ifs <;> norm_num1 <;> omega

theorem causal_det (n : ℕ) : (1 - step n).det = 1 := by
  have h : (1 - step n).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    simp [hij.ne',step,show i.val + 1 ≠ j.val by omega]
  rw [Matrix.det_of_isUpperTriangular h]
  simp [step]

theorem anchored (i : Fin (n+1)) (j : Fin n) :
    (primitive n * (1 - step n)) i j.succ = if i = j.succ then 1 else 0 := by
  rw [Matrix.mul_sub,mul_one,Matrix.sub_apply,mul_step]
  simp only [primitive,Matrix.of_apply,epsilon,Fin.le_def,Fin.ext_iff,
    Fin.val_succ,Fin.val_castSucc]
  split_ifs <;> norm_num1 <;> omega

theorem primitive_det (n : ℕ) : (primitive n).det = 1 / 2 := by
  have h : (primitive n * (1 - step n)).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    revert hij
    refine Fin.cases (fun hi => False.elim ((Fin.not_lt_zero i) hi)) (fun k hi => ?_) j
    rw [anchored,ite_eq_right hi.ne]
  have hd := Matrix.det_of_isLowerTriangular _ h
  rw [det_mul,causal_det,mul_one,Fin.prod_univ_succ] at hd
  have h₀ : (primitive n * (1 - step n)) 0 0 = 1 / 2 := by
    rw [Matrix.mul_sub,mul_one,Matrix.sub_apply]
    simp [primitive,epsilon,Matrix.mul_apply,step]
  simpa only [h₀,anchored,ite_true,prod_const_one,mul_one] using hd

theorem diff_det (n : ℕ) : (diff n).det = 2 := by
  have he := congrArg Matrix.det (fundamental n)
  rw [det_mul,primitive_det,det_one] at he
  linarith

end AH.Wick.Clock
