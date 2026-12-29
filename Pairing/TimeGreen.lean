module

public import Pairing.Discontinuity
public import Pairing.Motion
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! # The open time line solves a finite linear system, even at singular weights -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick
open GibbsTrace

variable {X : Type} [Fintype X] {n : ℕ}

def gate (x y : X) (a b : ℝ) : Single X := a • (1 : Single X) + b • transfer x y

theorem gate_right (x y : X) (a b : ℝ) :
    gate x y a b * f y = a • f y := by
  rw [gate,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,one_mul,transfer,
    mul_assoc,f_nil,mul_zero,smul_zero,add_zero]

theorem gate_shift (x y z : X) (a b : ℝ) :
    f z * gate x y a b - gate x y a b * f z =
      if x = z then b • f y else 0 := by
  have he := Transport.single_ad x y z
  unfold ad at he
  rw [gate,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_smul,mul_one,one_mul,add_sub_add_left_eq_sub,← smul_sub,← neg_sub,he]
  by_cases h : x = z <;> simp [h,Ne.symm]

variable (x y : Fin n → X) (a b : Fin n → ℝ)

def gates (i : Fin n) := gate (x i) (y i) (a i) (b i)

def closed := (ordered (gates x y a b)).trace

def broken (i m : Fin n) : Single X :=
  if m = i then (f (x i))ᵀ else gates x y a b m

def endpoint (i m : Fin n) : Single X :=
  if m = i then transfer (x i) (y i) else f (y m)

def openLine : SqR (Fin n) :=
  Matrix.of fun i m => (if i = m then 1 else a i) * epsilon i m *
    (replace (broken x y a b i) m (endpoint x y i m)).trace

theorem broken_erase (i : Fin n) (P : Single X) :
    replace (broken x y a b i) i P = replace (gates x y a b) i P := by
  unfold replace
  congr 1
  funext j
  by_cases e : j = i <;> simp [broken,e]

theorem erase_trace (i : Fin n) :
    a i * (replace (broken x y a b i) i 1).trace =
    closed x y a b - b i * openLine x y a b i i := by
  unfold closed
  conv_rhs => lhs; rw [← replace_self (gates x y a b) i]
  rw [show gates x y a b i = a i • (1 : Single X) + b i • transfer (x i) (y i) from rfl,
    replace_mix,trace_add,
    trace_smul,trace_smul,smul_eq_mul,smul_eq_mul]
  simp only [openLine,Matrix.of_apply,endpoint,ite_true,epsilon,le_refl,one_mul,broken_erase]
  ring

theorem broken_shift (i j m : Fin n) :
    f (y j) * broken x y a b i m - singleGrade i m • (broken x y a b i m * f (y j)) =
    if x m = y j then
      (if m = i then 1 else b m • endpoint x y i m) else 0 := by
  by_cases h : m = i
  · subst m
    simp only [broken,singleGrade,grade,mem_singleton,ite_true,neg_one_smul,sub_neg_eq_add,
      f_car]
    rw [eq_comm (a := y j)]
  simp only [broken,singleGrade,grade,mem_singleton,ite_eq_right h,one_smul,gates,
    gate_shift,endpoint]

theorem source_eq (i j m : Fin n) :
    a i * (epsilon m j * epsilon m i *
      (replace (broken x y a b i) m
        (f (y j) * broken x y a b i m - singleGrade i m •
          (broken x y a b i m * f (y j)))).trace) =
      (if m = i then 2 * closed x y a b * bareMatrix x y i j else 0) -
        2 * openLine x y a b i m * (b m * bareMatrix x y m j) := by
  rw [broken_shift]
  by_cases e : m = i
  · subst m
    rw [ite_eq_left rfl,ite_eq_left rfl,show epsilon i i = 1 by simp [epsilon],
      bareMatrix,Matrix.of_apply]
    by_cases h : x i = y j
    · rw [ite_eq_left h,ite_eq_left h,← mul_assoc, mul_comm (a i),mul_assoc,
        erase_trace]
      ring
    simp [h,replace_zero]
  have he := single_cross i m
  rw [show singleGrade i m = 1 by simp [singleGrade,grade,e],mul_one] at he
  rw [ite_eq_right e,ite_eq_right e,bareMatrix,Matrix.of_apply]
  by_cases h : x m = y j
  · rw [ite_eq_left h,ite_eq_left h,replace_smul,trace_smul,smul_eq_mul,he,
      openLine,Matrix.of_apply,ite_eq_right (Ne.symm e)]
    ring
  simp [h,replace_zero]

theorem endpoint_eq (i j : Fin n) :
    a i * (2 * epsilon i j * (replace (broken x y a b i) j
      (broken x y a b i j * f (y j))).trace) =
    2 * openLine x y a b i j * a j := by
  rw [openLine,Matrix.of_apply]
  by_cases e : j = i
  · subst j
    rw [ite_eq_left rfl,show broken x y a b i i = (f (x i))ᵀ by simp [broken],
      ← transfer,endpoint,ite_eq_left rfl]
    ring
  rw [ite_eq_right (Ne.symm e),show broken x y a b i j = gate (x j) (y j) (a j) (b j)
    by simp [broken,e,gates],gate_right,replace_smul,trace_smul,smul_eq_mul,endpoint,
    ite_eq_right e]
  ring

theorem open_system :
    openLine x y a b * pencil (bareMatrix x y) a b = closed x y a b • bareMatrix x y := by
  ext i j
  have he := congrArg (a i * ·) (jump_rule (f (y j)) (broken x y a b i) i j)
  rw [Finset.mul_sum,endpoint_eq] at he
  simp_rw [source_eq] at he
  rw [sum_sub_distrib,Finset.sum_ite_eq',ite_eq_left (mem_univ i)] at he
  simp_rw [mul_assoc (2:ℝ) (openLine _ _ _ _ _ _),← Finset.mul_sum] at he
  simp only [Matrix.mul_apply,pencil,Matrix.of_apply,Matrix.one_apply,mul_add,
    mul_ite,mul_zero,mul_one,sum_add_distrib,Finset.sum_ite_eq',mem_univ,ite_true,
    Matrix.smul_apply,smul_eq_mul]
  linarith only [he]

end AH.Wick
