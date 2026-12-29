module

public import Pairing.Tensor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An isometric family of real Kraus operators -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
open scoped Kronecker
namespace AH.Kraus
open Tensor GibbsTrace
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
abbrev Columns (ι κ : Type) := Matrix (ι × κ) ι ℝ
variable (C : Columns ι κ)

def part (k : κ) : SqR ι := Matrix.of fun i j => C (i,k) j

omit [DecidableEq ι] [DecidableEq κ] [Fintype κ] in
theorem part_mul (A : SqR ι) (k : κ) : part (C * A) k = part C k * A := by
  ext; rfl

theorem part_left (A : SqR ι) (k : κ) : part (left ι κ A * C) k = A * part C k := by
  ext i j
  change ((A ⊗ₖ (1 : SqR κ)) * C) (i,k) j = _
  simp [Matrix.mul_apply,Fintype.sum_prod_type,part,Matrix.one_apply]

omit [DecidableEq ι] [DecidableEq κ] in
theorem pair_sum (D : Columns ι κ) :
    Cᵀ*D = ∑ k, (part C k)ᵀ * part D k := by
  ext i j
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.sum_apply,transpose_apply,
    part,of_apply]
  rw [sum_comm]

theorem left_sum (A : SqR ι) :
    Cᵀ * left ι κ A * C = ∑ k, (part C k)ᵀ * A * part C k := by
  rw [Matrix.mul_assoc,pair_sum]
  simp only [part_left,Matrix.mul_assoc]

theorem diag_sum (z : κ → ℝ) :
    Cᵀ * right ι κ (diagonal z) * C = ∑ k, z k • ((part C k)ᵀ * part C k) := by
  have hd (k : κ) : part (right ι κ (diagonal z)*C) k = z k • part C k := by
    ext i j
    change (((1 : SqR ι) ⊗ₖ diagonal z) * C) (i,k) j = _
    simp [Matrix.mul_apply,Fintype.sum_prod_type,part,diagonal_apply,Matrix.one_apply]
  rw [Matrix.mul_assoc,pair_sum]
  simp only [hd,Matrix.mul_smul]

theorem rotate_left {U : SqR κ} (hu : Uᵀ * U = 1) (A : SqR ι) :
    (right ι κ Uᵀ * C)ᵀ * left ι κ A * (right ι κ Uᵀ * C) = Cᵀ * left ι κ A * C := by
  have he := mul_eq_one_comm.mp hu
  rw [transpose_mul,right_t,transpose_transpose,Matrix.mul_assoc Cᵀ,← (commute A U).eq,
    Matrix.mul_assoc Cᵀ,Matrix.mul_assoc (left ι κ A),← Matrix.mul_assoc (right ι κ U),← map_mul,he,map_one,Matrix.one_mul,Matrix.mul_assoc]

theorem rotate_right (U : SqR κ) (z : κ → ℝ) :
    (right ι κ Uᵀ * C)ᵀ * right ι κ (diagonal z) * (right ι κ Uᵀ * C) =
      Cᵀ * right ι κ (U * diagonal z * Uᵀ) * C := by
  simp only [transpose_mul,right_t,transpose_transpose,map_mul,Matrix.mul_assoc]

variable {C}

omit [DecidableEq κ] in
theorem normalize (hi : Cᵀ*C = 1) : ∑ k, (part C k)ᵀ * part C k = 1 :=
  (pair_sum C C).symm.trans hi

theorem rotate_unit (hi : Cᵀ*C = 1) {U : SqR κ} (hu : Uᵀ*U = 1) :
    (right ι κ Uᵀ * C)ᵀ * (right ι κ Uᵀ * C) = 1 := by
  rw [transpose_mul,right_t,transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc (right ι κ U),
    ← map_mul,mul_eq_one_comm.mp hu,map_one,Matrix.one_mul,hi]

omit [DecidableEq κ] in
theorem backward [Nonempty ι] (hi : Cᵀ*C = 1) {T : SqR ι} (ht : T.IsSymm) (β : ℝ) (k : κ) :
    ev T β (part C k * (part C k)ᵀ) ≤ 1 := by
  let B := part C k
  have he := congrArg (fun A : SqR ι => ev T β (B*A*Bᵀ)) (normalize hi)
  simp only [Matrix.mul_sum,Matrix.sum_mul,ev_sum,mul_one] at he
  have hn (i : κ) : 0 ≤ ev T β (B*((part C i)ᵀ*part C i)*Bᵀ) := by
    simpa only [transpose_mul,transpose_transpose,Matrix.mul_assoc] using
      ev_square ht β (part C i * Bᵀ)
  have hh := (single_le_sum (fun i _ => hn i) (mem_univ k)).trans_eq he
  have hf := ev_square ht β (1-B*Bᵀ)
  change ev T β (B*Bᵀ) ≤ 1
  simp only [transpose_sub,transpose_one,transpose_mul,transpose_transpose,Matrix.sub_mul,
    Matrix.mul_sub,one_mul,mul_one,Matrix.mul_assoc,ev_sub,ev_one ht] at hf
  change ev T β (B*(Bᵀ*B)*Bᵀ) ≤ ev T β (B*Bᵀ) at hh
  simp only [Matrix.mul_assoc] at hh
  linarith only [hf,hh]

end AH.Kraus
