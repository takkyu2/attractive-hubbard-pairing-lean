module

public import Pairing.Visible
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Local pin labels and the operator in their absence -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
open scoped Kronecker
namespace AH.Census
open GibbsTrace Records

variable {X I J : Type} [Fintype X] [Fintype J] (e : J ↪ X) (z w : Fock J)

def accepts (p : J × Bool) := z.1 p.1 = p.2 ∧ z.2 p.1 = p.2

theorem pin_val (p : X × Bool) (a b : Bits X) :
    pin p a b = if a = b ∧ a p.1 = p.2 then 1 else 0 := by
  rcases p with ⟨x,v⟩
  by_cases he : a = b
  · subst b
    cases v <;> cases h : a x <;> simp [pin,occ,h]
  cases v <;> simp [pin,occ,he]

omit [Fintype J] in
theorem seal_entry (p : J × Bool) (a b : Fock X) :
    sealAt (lift e p) a b = if a = b ∧ accepts (restrict e a) p then 1 else 0 := by
  rw [sealAt,kronecker_apply,pin_val,pin_val]
  simp only [lift,accepts,restrict,Function.comp_apply,Prod.ext_iff]
  by_cases h : a.1 = b.1 <;> by_cases k : a.2 = b.2 <;>
    by_cases u : a.1 (e p.1) = p.2 <;> by_cases v : a.2 (e p.1) = p.2 <;> simp_all

theorem allows (p : J × Bool) :
    select e z * sealAt (lift e p) = if accepts z p then select e z else 0 := by
  ext a b
  rw [select,Matrix.diagonal_mul,seal_entry]
  simp only [Matrix.ite_apply,Matrix.diagonal_apply,Matrix.zero_apply]
  by_cases h : restrict e a = z
  · subst z
    split_ifs <;> simp_all
  split_ifs <;> simp_all

theorem allows_count :
    select e z * (∑ p : J × Bool, sealAt (lift e p)) =
      ((even z).card : ℝ) • select e z := by
  rw [Finset.mul_sum,Fintype.sum_prod_type]
  have he (j : J) : ∑ v, select e z * sealAt (lift e (j,v)) =
      if z.1 j = z.2 j then select e z else 0 := by
    simp only [Fintype.sum_bool,allows,accepts]
    rcases Bool.eq_false_or_eq_true (z.1 j) with ha|ha <;>
      rcases Bool.eq_false_or_eq_true (z.2 j) with hb|hb <;> simp [ha,hb]
  simp_rw [he]
  rw [← sum_filter,sum_const,Nat.cast_smul_eq_nsmul]
  rfl

theorem select_ne (h : z ≠ w) : select e z * select e w = 0 := by
  rw [select,select,diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply,Matrix.zero_apply]
  split_ifs <;> simp_all

variable [Fintype I] [AddCommGroup X] (δ : I → X) (t U μ β u : ℝ)

theorem held :
    select e z * visible e δ t U μ β u none * select e z =
      select e z * Wire.stepM (H δ t U μ + (U/2*(even z).card) • (1 : Op X)) (u*β) * select e z := by
  rw [visible_none,Matrix.mul_sub,Matrix.mul_smul,allows_count,Wire.stepM,Wire.stepM]
  simp only [Matrix.mul_add,mul_one,Matrix.mul_smul,Matrix.mul_neg]
  congr 1
  module

theorem changed (h : z ≠ w) :
    select e z * visible e δ t U μ β u none * select e w =
      (u*β*t) • (select e z * kinetic δ * select e w) := by
  have hd {A : Op X} (ha : ∀ i j, i ≠ j → A i j = 0) : select e z * A * select e w = 0 := by
    ext i j
    rw [select,select,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.zero_apply]
    by_cases he : i = j
    · subst j
      split_ifs <;> simp_all
    rw [ha i j he,mul_zero,zero_mul]
  have he : select e z * N X * select e w = 0 :=
    hd (by intro i j hij; simp [N,num_diag,Matrix.sum_apply,hij])
  have hf : select e z * double X * select e w = 0 :=
    hd (by intro i j hij; simp [double,num_diag,Matrix.sum_apply,hij])
  rw [visible_none,Matrix.mul_sub,Matrix.mul_smul,allows_count,Wire.stepM,H]
  simp only [Matrix.mul_add,Matrix.add_mul,mul_one,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_neg,Matrix.mul_sub,Matrix.sub_mul,neg_mul,he,hf,select_ne _ _ _ h]
  module

end AH.Census
