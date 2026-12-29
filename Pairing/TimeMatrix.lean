module

public import Pairing.InterlacedMinor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A finite spacetime determinant for arbitrary rank-one gates -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick
open GibbsTrace

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem ordered_unit (n : ℕ) :
    ordered (fun _ : Fin n => (1 : SqR ι)) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [ordered,List.ofFn_succ,List.prod_cons,one_mul] using ih

theorem ordered_single (i : Fin n) (P : SqR ι) :
    ordered (fun l => if l = i then P else 1) = P := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [ordered,List.ofFn_succ,List.prod_cons,ite_true,Fin.succ_ne_zero,ite_false]
      rw [show (List.ofFn (fun _ : Fin n => (1 : SqR ι))).prod = 1 from ordered_unit _,mul_one]
    simpa only [ordered,List.ofFn_succ,List.prod_cons,(Fin.succ_ne_zero _).symm,
      ite_false,one_mul,Fin.succ_inj] using ih j

theorem two_ordered (i j : Fin n) (P Q : SqR ι) :
    (ordered (fun l => (if l = i then P else 1) * (if l = j then Q else 1))).trace =
      (P*Q).trace := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun a => ?_) i
    · refine Fin.cases ?_ (fun k => ?_) j
      · simp only [ordered,List.ofFn_succ,List.prod_cons,ite_true,Fin.succ_ne_zero,ite_false,mul_one]
        rw [show (List.ofFn (fun _ : Fin n => (1 : SqR ι))).prod = 1 from ordered_unit _,mul_one]
      simp only [ordered,List.ofFn_succ,List.prod_cons,ite_true,Fin.succ_ne_zero,(Fin.succ_ne_zero _).symm,
        ite_false,one_mul,mul_one,Fin.succ_inj]
      rw [show (List.ofFn (fun l => if l = k then Q else 1)).prod = Q from ordered_single k Q]
    refine Fin.cases ?_ (fun b => ?_) j
    · simp only [ordered,List.ofFn_succ,List.prod_cons,ite_true,Fin.succ_ne_zero,(Fin.succ_ne_zero _).symm,
        ite_false,one_mul,mul_one,Fin.succ_inj]
      rw [show (List.ofFn (fun l => if l = a then P else 1)).prod = P from ordered_single a P,
        trace_mul_comm]
    simpa only [ordered,List.ofFn_succ,List.prod_cons,(Fin.succ_ne_zero _).symm,
      ite_false,one_mul,Fin.succ_inj] using ih a b

variable {X : Type} [Fintype X] (x y : Fin n → X) (a b : Fin n → ℝ)

def bareMatrix : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if x i = y j then epsilon i j / 2 else 0

def dimension (X : Type) [Fintype X] := (Fintype.card (Bits X) : ℝ)

theorem dim_pos : 0 < dimension X := by unfold dimension; positivity

theorem bare_quiet (X : Type) [Fintype X] (n : ℕ) :
    quiet (fun _ : Fin n => (1 : Single X)) (fun _ => 1) = dimension X := by
  simp only [quiet,one_mul,ordered_unit,trace_one,dimension]

theorem bare_response :
    responseMatrix (fun _ => 1) (fun _ => 1) x y = bareMatrix x y := by
  ext i j
  have ht : markedTrace (fun _ => 1) (fun _ => 1) x y i j = (transfer (x i) (y j)).trace := by
    have hs (l : Fin n) (G : Fin n → Single X) (k : Fin n) :
        (if l = k then G l else 1) = if l = k then G k else 1 := by split <;> simp [*]
    unfold markedTrace
    simp only [one_mul]
    simp_rw [hs _ (fun l => (f (x l))ᵀ) i,hs _ (fun l => f (y l)) j]
    exact two_ordered i j _ _
  have he := congrArg Matrix.trace (f_car (y j) (x i))
  rw [trace_add,trace_mul_comm,← transfer] at he
  rw [responseMatrix,Matrix.of_apply,ht,bare_quiet,bareMatrix,Matrix.of_apply]
  have hp := dim_pos (X := X)
  by_cases h : x i = y j
  · rw [ite_eq_left h.symm,trace_one] at he
    rw [ite_eq_left h]
    change _ + _ = dimension X at he
    field_simp
    linarith only [congrArg (epsilon i j * ·) he]
  rw [ite_eq_right (Ne.symm h),trace_zero] at he
  rw [ite_eq_right h,show (transfer (x i) (y j)).trace = 0 by linarith only [he],mul_zero,zero_div]

theorem gate_det :
    (ordered (fun i => a i • (1 : Single X) + b i • transfer (x i) (y i))).trace =
      dimension X * (pencil (bareMatrix x y) a b).det := by
  have he := simultaneous (fun _ => 1) (fun _ => 1) x y (fun _ => pure_one) (fun _ => pure_one)
    (by rw [bare_quiet]; exact dim_pos.ne') a b
  rw [bare_quiet,bare_response] at he
  simpa only [mark,one_mul,transfer] using he

end AH.Wick
