module

public import Pairing.Amplitude
public import Pairing.Tensor
import Pairing.SpinAlgebra
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! # A bilinear identity for possibly singular Gaussian records

The operator moving a fermion to the second copy commutes with the
tensor square. No inverse is needed, even at a prescribed occupation.
-/

@[expose] public section
noncomputable section
open Classical Matrix Finset NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace AH.Wick
open GibbsTrace Records
variable {X : Type} [Fintype X]

def copier (X : Type) [Fintype X] : Op X := ∑ x : X, f x ⊗ₖ (f x)ᵀ

abbrev onL (A : Single X) : Op X := Tensor.left (Bits X) (Bits X) A
abbrev onR (A : Single X) : Op X := Tensor.right (Bits X) (Bits X) A

theorem shift_L (y : X) :
    copier X * onL (f y) + onL (f y) * copier X = 0 := by
  change copier X * (f y ⊗ₖ (1 : Single X)) + (f y ⊗ₖ 1) * copier X = 0
  simp only [copier,Finset.sum_mul,Finset.mul_sum,← sum_add_distrib,← mul_kronecker_mul,
    mul_one,one_mul,← add_kronecker,f_anti,zero_kronecker,sum_const_zero]

theorem shift_Lt (y : X) :
    copier X * onL (f y)ᵀ + onL (f y)ᵀ * copier X = onR (f y)ᵀ := by
  change copier X * ((f y)ᵀ ⊗ₖ (1 : Single X)) + ((f y)ᵀ ⊗ₖ 1) * copier X = 1 ⊗ₖ (f y)ᵀ
  simp only [copier,Finset.sum_mul,Finset.mul_sum,← sum_add_distrib,← mul_kronecker_mul,
    mul_one,one_mul,← add_kronecker,f_car]
  rw [sum_eq_single_of_mem y (mem_univ _),ite_eq_left rfl]
  intro x _ hx
  rw [ite_eq_right hx,zero_kronecker]

theorem shift_R (y : X) :
    copier X * onR (f y) + onR (f y) * copier X = onL (f y) := by
  change copier X * ((1 : Single X) ⊗ₖ f y) + (1 ⊗ₖ f y) * copier X = f y ⊗ₖ 1
  simp only [copier,Finset.sum_mul,Finset.mul_sum,← sum_add_distrib,← mul_kronecker_mul,
    mul_one,one_mul,← kronecker_add,add_comm ((f _)ᵀ * f y),f_car]
  rw [sum_eq_single_of_mem y (mem_univ _),ite_eq_left rfl]
  intro x _ hx
  rw [ite_eq_right hx.symm,kronecker_zero]

theorem shift_Rt (y : X) :
    copier X * onR (f y)ᵀ + onR (f y)ᵀ * copier X = 0 := by
  have h (x : X) : (f x)ᵀ * (f y)ᵀ + (f y)ᵀ * (f x)ᵀ = 0 := by
    rw [← transpose_mul,← transpose_mul,← transpose_add,f_anti,transpose_zero]
  change copier X * ((1 : Single X) ⊗ₖ (f y)ᵀ) + (1 ⊗ₖ (f y)ᵀ) * copier X = 0
  simp only [copier,Finset.sum_mul,Finset.mul_sum,← sum_add_distrib,← mul_kronecker_mul,
    mul_one,one_mul,← kronecker_add,h,kronecker_zero,sum_const_zero]

theorem twice {A B C D : Op X} (ha : copier X * A + A * copier X = C)
    (hb : copier X * B + B * copier X = D) :
    ad (copier X) (A*B) = C*B-A*D := by
  rw [ad,← ha,← hb]
  noncomm_ring

def Pure (P : Single X) := Commute (copier X) (P ⊗ₖ P)

theorem main_L (x : X) : Pure (f x) := by
  have he := twice (shift_L x) (shift_R x)
  rw [onL,onR,Tensor.product,zero_mul,← map_mul,f_nil,map_zero,sub_zero] at he
  exact sub_eq_zero.mp he

theorem main_R (x : X) : Pure (f x)ᵀ := by
  have he := twice (shift_Lt x) (shift_Rt x)
  rw [onL,onR,Tensor.product,mul_zero,← map_mul,← transpose_mul,f_nil,transpose_zero,
    map_zero,sub_zero] at he
  exact sub_eq_zero.mp he

theorem pure_one : Pure (1 : Single X) := by
  rw [Pure,one_kronecker_one]
  exact Commute.one_right _

theorem Pure.mul {P Q : Single X} (hp : Pure P) (hq : Pure Q) : Pure (P*Q) := by
  rw [Pure,mul_kronecker_mul]
  exact Commute.mul_right hp hq

theorem pure_pin (p : X × Bool) : Pure (pin p) := by
  unfold pin
  split
  · rw [← ft_f]
    exact (main_R _).mul (main_L _)
  rw [← f_ft]
  exact (main_L _).mul (main_R _)

theorem pure_transfer (x y : X) : Pure (transfer x y) := (main_R _).mul (main_L _)

theorem exchange (x y : X) :
    ad (copier X) (onL (transfer x y) + onR (transfer x y)) = 0 := by
  have hl := twice (shift_Lt x) (shift_L y)
  have hr := twice (shift_Rt x) (shift_R y)
  simp only [onL,onR,transfer,map_mul,Wire.ad_add_right] at hl hr ⊢
  rw [hl,hr,mul_zero,zero_mul,sub_zero,zero_sub,add_neg_cancel]

theorem pure_exponential {A : Single X}
    (h : ad (copier X) (onL A + onR A) = 0) : Pure (exp A) := by
  have h₁ : onL (exp A) = exp (onL A) :=
    map_exp (Tensor.left _ _) (Tensor.left _ _).toLinearMap.continuous_of_finiteDimensional _
  have h₂ : onR (exp A) = exp (onR A) :=
    map_exp (Tensor.right _ _) (Tensor.right _ _).toLinearMap.continuous_of_finiteDimensional _
  have hc : Commute (copier X) (onL A + onR A) := sub_eq_zero.mp h
  have he : exp A ⊗ₖ exp A = exp (onL A + onR A) := by
    rw [Matrix.exp_add_of_commute _ _ (Tensor.commute ..),← h₁,← h₂,Tensor.product]
  rw [Pure,he]
  exact hc.exp_right

theorem pure_free {I : Type} [Fintype I] [AddCommGroup X] (δ : I → X) (t μ β u : ℝ) :
    Pure (exp (u • oneColor δ t μ β)) := by
  have h (x : X) : ad (copier X) (onL (occ x) + onR (occ x)) = 0 := by
    rw [← ft_f]
    exact exchange _ _
  apply pure_exponential
  simp only [oneColor,onL,onR,map_add,map_smul,map_sum]
  rw [← smul_add,Wire.ad_smul_right,add_add_add_comm,← smul_add,← smul_add,
    ← sum_add_distrib,← sum_add_distrib,Wire.ad_add_right]
  have hc := exchange (X := X)
  unfold onL onR at h hc
  simp only [Wire.ad_smul_right,Wire.ad_sum_right,hc,h,sum_const_zero,
    smul_zero,add_zero]

theorem pure_prod {k : ℕ} {T : Fin k → Single X} (h : ∀ i, Pure (T i)) :
    Pure (List.ofFn T).prod := by
  induction k with
  | zero => rw [List.ofFn_zero,List.prod_nil]; exact pure_one
  | succ k ih =>
    rw [List.ofFn_succ,List.prod_cons]
    exact (h 0).mul (ih (fun i => h i.succ))

end AH.Wick
