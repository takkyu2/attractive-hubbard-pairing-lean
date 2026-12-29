module

public import Pairing.Trial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Isometric comparison with an auxiliary quantum system -/

@[expose] public section
noncomputable section
open Classical Matrix NormedSpace Finset
open scoped Kronecker Matrix.Norms.Operator
namespace AH.Tensor
open GibbsTrace

variable (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def left : SqR ι →ₐ[ℝ] SqR (ι × κ) where
  toFun := fun A => A ⊗ₖ 1
  map_zero' := zero_kronecker _
  map_add' _ _ := add_kronecker ..
  map_one' := one_kronecker_one
  map_mul' := by intro A B; rw [← mul_kronecker_mul,one_mul]
  commutes' := by
    intro r
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,smul_kronecker,
      one_kronecker_one]

def right : SqR κ →ₐ[ℝ] SqR (ι × κ) where
  toFun := fun A => 1 ⊗ₖ A
  map_zero' := kronecker_zero _
  map_add' _ _ := kronecker_add ..
  map_one' := one_kronecker_one
  map_mul' := by intro A B; rw [← mul_kronecker_mul,one_mul]
  commutes' := by
    intro r
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,kronecker_smul,
      one_kronecker_one]

variable {ι κ}
theorem left_t (A : SqR ι) : (left ι κ A)ᵀ = left ι κ Aᵀ := by
  change (A ⊗ₖ (1:SqR κ))ᵀ = Aᵀ ⊗ₖ 1
  rw [kron_t,transpose_one]
theorem right_t (A : SqR κ) : (right ι κ A)ᵀ = right ι κ Aᵀ := by
  change ((1:SqR ι) ⊗ₖ A)ᵀ = 1 ⊗ₖ Aᵀ
  rw [kron_t,transpose_one]

theorem product (A : SqR ι) (B : SqR κ) : left ι κ A * right ι κ B = A ⊗ₖ B := by
  change (A ⊗ₖ (1:SqR κ)) * ((1:SqR ι) ⊗ₖ B) = _
  rw [← mul_kronecker_mul,mul_one,one_mul]

theorem commute (A : SqR ι) (B : SqR κ) : Commute (left ι κ A) (right ι κ B) := by
  rw [commute_iff_eq,product]
  change _ = ((1:SqR ι) ⊗ₖ B) * (A ⊗ₖ (1:SqR κ))
  rw [← mul_kronecker_mul,mul_one,one_mul]

theorem partition (A : SqR ι) (B : SqR κ) :
    total (left ι κ A + right ι κ B) 1 = total A 1 * total B 1 := by
  have h (A : SqR ι) : exp (left ι κ A) = left ι κ (exp A) :=
    (map_exp (left ι κ) (left ι κ).toLinearMap.continuous_of_finiteDimensional _).symm
  have h' (B : SqR κ) : exp (right ι κ B) = right ι κ (exp B) :=
    (map_exp (right ι κ) (right ι κ).toLinearMap.continuous_of_finiteDimensional _).symm
  simp only [total,thermal,smul_add,← map_smul]
  rw [Matrix.exp_add_of_commute _ _ (commute ..),h,h',product,trace_kronecker]

variable [Nonempty ι] [Nonempty κ]

theorem compare {A : SqR ι} {B : SqR κ} (ha : A.IsSymm) (hb : B.IsSymm) (β : ℝ)
    {C : Matrix (ι × κ) ι ℝ} (hc : Cᵀ*C = 1) :
    β * ev A β (A - Cᵀ * left ι κ A * C) ≤
    Real.log (total B 1) + ev A β (Cᵀ * right ι κ B * C) := by
  have h : (left ι κ (β • A) + right ι κ B).IsSymm := by
    rw [IsSymm,transpose_add,left_t,right_t,transpose_smul,ha.eq,hb.eq]
  have he := compress (ha.smul β) h zero_lt_one hc
  have eg : Gibbs (β • A) 1 = Gibbs A β := by simp [Gibbs,total,thermal,smul_smul]
  have e (D : SqR ι) : ev (β • A) 1 D = ev A β D := by rw [ev,eg]; rfl
  rw [pot,pot,partition,Real.log_mul (total_pos (ha.smul β).eq 1).ne'
    (total_pos hb.eq 1).ne',div_one,div_one,e,map_smul,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.smul_mul,ev_sub,ev_add,ev_smul,ev_smul] at he
  rw [ev_sub]
  linarith only [he]

end AH.Tensor
