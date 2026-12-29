module

public import Pairing.SparseRows
public import Pairing.Majorant
import Mathlib.Tactic.Linarith

/-! # A pin-to-pin interval with a fixed occupation -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace

def past (n : ℕ) : SqR (Fin (n+1)) := Matrix.of fun i j => if i ≤ j then 1 else 0

theorem past_inverse (n : ℕ) : (1 - step n) * past n = 1 := by
  rw [Matrix.sub_mul,one_mul]
  ext i j
  refine Fin.lastCases ?_ (fun k => ?_) i
  · rw [Matrix.sub_apply,step_last,sub_zero]
    simp only [past,Matrix.of_apply,Matrix.one_apply]
    have hj := Fin.le_last j
    split_ifs <;> first | rfl | omega
  rw [Matrix.sub_apply,step_mul]
  simp only [past,Matrix.of_apply,Matrix.one_apply,Fin.le_def,Fin.ext_iff,
    Fin.val_succ,Fin.val_castSucc]
  split_ifs <;> norm_num1 <;> omega

theorem past_left (n : ℕ) : past n * (1 - step n) = 1 := by
  rw [← Matrix.inv_eq_right_inv (past_inverse n)]
  exact Matrix.nonsing_inv_mul _ (isUnit_det_of_right_inverse (past_inverse n))

def segment (n : ℕ) (p : Bool) : SqR (Fin (n+1)) :=
  if p then 1 - step n else -(1 - step n)ᵀ

def kernel (n : ℕ) (p : Bool) : SqR (Fin (n+1)) :=
  if p then past n else -(past n)ᵀ

theorem segment_det (n : ℕ) (p : Bool) : |(segment n p).det| = 1 := by
  cases p <;> simp only [segment,Bool.false_eq_true,ite_false,ite_true,det_neg,det_transpose,
    causal_det,mul_one,abs_pow,abs_neg,abs_one,one_pow]

theorem segment_inv (n : ℕ) (p : Bool) : (segment n p)⁻¹ = kernel n p := by
  apply Matrix.inv_eq_right_inv
  cases p
  · simp only [segment,kernel,Bool.false_eq_true,ite_false,neg_mul_neg,← Matrix.transpose_mul,
      past_left,transpose_one]
  exact past_inverse n

theorem kernel_bound {n : ℕ} (p : Bool) (i j : Fin (n+1)) : |kernel n p i j| ≤ 1 := by
  cases p <;> simp only [kernel,Bool.false_eq_true,ite_false,ite_true,past,Matrix.neg_apply,
    Matrix.transpose_apply,Matrix.of_apply,abs_neg] <;> split <;> simp

def active {n : ℕ} (p : Bool) (i : Fin n) : Fin (n+1) := if p then i.castSucc else i.succ

theorem segment_row {n : ℕ} (p : Bool) (i : Fin n) (j : Fin (n+1)) :
    segment n p (active p i) j =
    (if i.castSucc = j then 1 else 0) - (if i.succ = j then 1 else 0) := by
  cases p <;>
    simp only [segment,active,Bool.false_eq_true,ite_false,ite_true,Matrix.neg_apply,
      Matrix.transpose_apply,Matrix.sub_apply,Matrix.one_apply,step,Matrix.of_apply,
      Fin.ext_iff,Fin.val_castSucc,Fin.val_succ]
  split_ifs <;> norm_num1 <;> omega

theorem kernel_active {n : ℕ} (p : Bool) (i j : Fin n) :
    kernel n p i.castSucc (active p j) =
    (if i ≤ j then (1:ℝ) else 0) - (if p then 0 else 1) := by
  cases p <;>
    simp only [kernel,past,active,Bool.false_eq_true,ite_false,ite_true,Matrix.neg_apply,
      Matrix.transpose_apply,Matrix.of_apply,Fin.le_def,Fin.val_castSucc,Fin.val_succ]
  all_goals split_ifs <;> norm_num1 <;> omega

end AH.Wick.Clock
