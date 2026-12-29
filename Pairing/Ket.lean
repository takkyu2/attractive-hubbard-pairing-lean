module

public import Pairing.Budget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Unnormalised trial vectors in electron Fock space -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH
open GibbsTrace

abbrev Ket (X : Type) := Matrix (Fock X) Unit ℝ

variable {X : Type} [Fintype X]
def bracket (v : Ket X) (B : Op X) := (vᵀ * B * v).trace
def mass (v : Ket X) := (vᵀ*v).trace
def Paired (v : Ket X) := ∀ x : X, mismatch x * v = 0

variable (v : Ket X)
theorem mass_sum : mass v = ∑ a, (v a ())^2 := by
  simp [mass,trace,Matrix.mul_apply,sq]
theorem mass_nonneg : 0 ≤ mass v := by
  rw [mass_sum]; exact sum_nonneg fun _ _ => sq_nonneg _
theorem mass_mat : vᵀ*v = mass v • (1 : Matrix Unit Unit ℝ) := by
  ext i j; cases i; cases j; simp [mass,trace]
theorem mass_smul (r : ℝ) : mass (r • v) = r^2 * mass v := by
  simp only [mass,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,trace_smul,smul_eq_mul,sq,mul_assoc]
theorem mass_mul (B : Op X) : mass (B*v) = bracket v (Bᵀ*B) := by
  simp only [mass,bracket,transpose_mul,Matrix.mul_assoc]
theorem bracket_congr {B C : Op X} (e : B*v = C*v) : bracket v B = bracket v C := by
  rw [bracket,bracket,Matrix.mul_assoc,e,Matrix.mul_assoc]
theorem bracket_zero : bracket v 0 = 0 := by simp [bracket]
theorem bracket_one : bracket v 1 = mass v := by simp [bracket,mass]
theorem bracket_t (B : Op X) : bracket v Bᵀ = bracket v B := by
  rw [bracket,bracket,← trace_transpose (vᵀ * B * v),transpose_mul,transpose_mul,
    transpose_transpose,Matrix.mul_assoc]
theorem bracket_add (B C : Op X) : bracket v (B+C) = bracket v B + bracket v C := by
  simp only [bracket,Matrix.mul_add,Matrix.add_mul,trace_add]
theorem bracket_sub (B C : Op X) : bracket v (B-C) = bracket v B - bracket v C := by
  simp only [bracket,Matrix.mul_sub,Matrix.sub_mul,trace_sub]
theorem bracket_smul (r : ℝ) (B : Op X) : bracket v (r • B) = r * bracket v B := by
  simp only [bracket,Matrix.mul_smul,Matrix.smul_mul,trace_smul,smul_eq_mul]
theorem bracket_sum {α : Type} (d : Finset α) (f : α → Op X) :
    bracket v (∑ x ∈ d, f x) = ∑ x ∈ d, bracket v (f x) := by
  simp only [bracket,Matrix.mul_sum,Matrix.sum_mul,trace_sum]

theorem trial {B : Op X} (h : B.IsSymm) {β : ℝ} (hb : 0 < β) (hv : 0 < mass v) :
    pot B β * mass v ≤ bracket v B := by
  let r := (Real.sqrt (mass v))⁻¹
  have hr : r*r = (mass v)⁻¹ := by
    rw [← sq]; unfold r; rw [inv_pow,Real.sq_sqrt hv.le]
  have hc : (r • v)ᵀ*(r • v) = 1 := by
    rw [transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hr,mass_mat,smul_smul,
      inv_mul_cancel₀ hv.ne',one_smul]
  have hi := pure_trial h hb hc
  rw [transpose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hr,trace_smul,
    smul_eq_mul,← bracket,← div_eq_inv_mul,le_div_iff₀ hv] at hi
  exact hi

theorem bracket_bound {B : Op X} {r : ℝ} (h : Bound B r) :
    bracket v B ≤ r * mass v := by
  let D : Op X := Matrix.of fun a _ => v a ()
  have e := column_bound h D (vac X)
  simp only [Matrix.mul_apply,transpose_apply,D,of_apply] at e
  simp only [bracket,mass,trace,diag_apply,Fintype.sum_unique,Matrix.mul_apply,transpose_apply]
  linarith only [e]

variable {v}
namespace Paired
variable (hv : Paired v)
include hv

theorem defects_zero : defects X * v = 0 := by
  simp only [defects,Matrix.sum_mul,show ∀ x : X, mismatch x * v = 0 from hv,sum_const_zero]

theorem num_eq_pair (s : Bool) (x : X) : num s x * v = pair x x * v := by
  have h := congrArg (fun A : Ket X => num s x * A) (hv x)
  change num s x * (mismatch x * v) = num s x * 0 at h
  have e : num s x * mismatch x = num s x - pair x x := by
    have hn : num s x * num (!s) x = pair x x := by
      cases s
      · exact num_eq _
      · rw [Bool.not_true,commute_n,num_eq]
    rw [mismatch_expand s,hn,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_add,n_sq,hn,num_pair]
    abel
  rw [← Matrix.mul_assoc,e,Matrix.sub_mul,Matrix.mul_zero,sub_eq_zero] at h
  exact h

theorem singles_zero (s : Bool) (x : X) : sing s x * v = 0 := by
  rw [sing,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.mul_assoc,hv.num_eq_pair (!s),
    ← Matrix.mul_assoc,num_pair,hv.num_eq_pair,sub_self]

theorem odd_zero {x : X} {B : Op X} (h : OddAt x B) : bracket v B = 0 := by
  have he : vᵀ * mismatch x = 0 := by
    simpa only [transpose_mul,mismatch_t,transpose_zero] using congrArg Matrix.transpose (hv x)
  rw [← show mismatch x * B + B * mismatch x = B from h,bracket_add,bracket,bracket,
    ← Matrix.mul_assoc,he,Matrix.zero_mul,Matrix.zero_mul,trace_zero,
    Matrix.mul_assoc _ _ v,Matrix.mul_assoc,hv x,Matrix.mul_zero,Matrix.mul_zero,trace_zero,add_zero]

end Paired
end AH
