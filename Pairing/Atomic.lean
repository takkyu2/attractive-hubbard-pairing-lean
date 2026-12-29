module

public import Pairing.RefCount
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module

/-! # Atomic partition function at the upper endpoint of the interpolation -/

@[expose] public section
noncomputable section
open Classical Matrix Finset NormedSpace

namespace AH.Walk
open GibbsTrace

variable {X I : Type} [Fintype X]

def fee (τ : ℝ) (s : Bool × Bool) := if s = (false,false) then 0 else τ
def atom (X : Type) [Fintype X] (τ : ℝ) := τ • double X + τ • defects X

theorem atom_symm (X : Type) [Fintype X] (τ : ℝ) : (atom X τ).IsSymm :=
  ((double_symm _).smul τ).add ((defects_symm _).smul τ)

def pack (X : Type) : Fock X ≃ (X → Bool × Bool) where
  toFun s x := (s.1 x,s.2 x)
  invFun f := (fun x => (f x).1,fun x => (f x).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem atom_diag (X : Type) [Fintype X] (τ : ℝ) :
    atom X τ = diagonal fun s => ∑ x, fee τ (pack X s x) := by
  have e : atom X τ = τ • (N X - double X) := by
    rw [atom,defects_eq]; module
  ext a b
  rw [e,diagonal_apply]
  by_cases h : a = b
  · subst b
    simp only [N,double,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,Matrix.sum_apply,
      Matrix.add_apply,num_diag,diagonal_apply_eq,← sum_sub_distrib,Finset.mul_sum,
      ↓reduceIte]
    apply sum_congr rfl
    intro x _
    cases hu : a.1 x <;> cases hd : a.2 x <;> simp [pack,fee,hu,hd]
  simp [N,double,Matrix.sum_apply,num_diag,h]

theorem atom_total (X : Type) [Fintype X] (τ : ℝ) :
    total (atom X τ) 1 = (1 + 3 * Real.exp (-τ))^Fintype.card X := by
  have he : ∑ s, Real.exp (-fee τ s) = 1+3*Real.exp (-τ) := by
    simp [Fintype.sum_prod_type,fee]
    ring
  rw [total,thermal,atom_diag,← diagonal_smul,Matrix.exp_diagonal,trace_diagonal]
  simp only [Pi.coe_exp,Pi.smul_apply,smul_eq_mul,neg_one_mul,← sum_neg_distrib,
    ← Real.exp_eq_exp_ℝ, Real.exp_sum]
  rw [← he,← card_univ,← prod_const,
    Fintype.prod_sum (κ := fun _ : X => Bool × Bool) (fun _ s => Real.exp (-fee τ s))]
  exact Fintype.sum_equiv (pack X) _ _ (fun _ => rfl)

theorem atom_log (X : Type) [Fintype X] (τ : ℝ) :
    Real.log (total (atom X τ) 1) ≤ Fintype.card X * (3 * Real.exp (-τ)) := by
  rw [atom_total,Real.log_pow]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + 3*Real.exp (-τ) by positivity)]

variable [AddCommGroup X] [Fintype I] (δ : I → X) {τ : ℝ}

theorem ref_ge_atom (hτ : 0 ≤ τ) :
    Real.log (total (refHam δ τ τ τ) 1) ≤ Real.log (total (atom X τ) 1) := by
  have ha := ref_symm δ τ τ τ
  have h := pot_comparison ha.eq (atom_symm X τ).eq (by norm_num : (0:ℝ)<1)
  have he : atom X τ - refHam δ τ τ τ =
      -(τ • (∑ x, ∑ i, (q x - q (x+δ i))ᵀ * (q x - q (x+δ i)))) := by
    rw [← reorder_reference,reference,map_add,map_add,map_smul,map_smul,map_smul,
      reorder_defects,reorder_double,atom]
    simp only [map_sum,pairGrad,map_mul,(reorder X).transp,map_sub,q]
    abel
  have hp : 0 ≤ ev (refHam δ τ τ τ) 1
      (τ • (∑ x, ∑ i, (q x - q (x+δ i))ᵀ * (q x - q (x+δ i)))) := by
    simp only [ev_smul,ev_sum]
    exact mul_nonneg hτ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => ev_square ha 1 _)
  rw [he,mul_neg,trace_neg,← ev,pot,pot,div_one,div_one] at h
  linarith only [hp,h]

end AH.Walk
