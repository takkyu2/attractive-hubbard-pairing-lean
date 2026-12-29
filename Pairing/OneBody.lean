module

public import Pairing.Metzler
public import Pairing.Geometry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! # Auxiliary one-body heat kernel -/

@[expose] public section
noncomputable section
open Classical Matrix Finset NormedSpace Filter Topology
open scoped Matrix.Norms.Operator
namespace AH

section Eigen
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def actOn (A : Matrix ι ι ℝ) (v : ι → E) (x : ι) := ∑ y, A x y • v y

omit [DecidableEq ι] in
theorem act_comp (A B : Matrix ι ι ℝ) (v : ι → E) (x : ι) :
    actOn (A*B) v x = actOn A (actOn B v) x := by
  simp only [actOn,Matrix.mul_apply,sum_smul,Finset.smul_sum,smul_smul]
  rw [sum_comm]

theorem act_one (v : ι → E) (x : ι) : actOn 1 v x = v x := by
  simp [actOn,Matrix.one_apply,ite_smul]

omit [DecidableEq ι] in
theorem act_add (A B : Matrix ι ι ℝ) (v : ι → E) (x : ι) :
    actOn (A+B) v x = actOn A v x + actOn B v x := by
  simp only [actOn, Matrix.add_apply, add_smul, sum_add_distrib]

omit [DecidableEq ι] in
theorem act_smul (r : ℝ) (A : Matrix ι ι ℝ) (v : ι → E) (x : ι) :
    actOn (r • A) v x = r • actOn A v x := by
  simp only [actOn, Matrix.smul_apply, smul_eq_mul, Finset.smul_sum,smul_smul]

theorem act_pow (A : Matrix ι ι ℝ) (v : ι → E) (a : ℝ)
    (h : ∀ x, actOn A v x = a • v x) (x : ι) (n : ℕ) :
    actOn (A^n) v x = (a^n) • v x := by
  induction n generalizing x with
  | zero => rw [pow_zero,pow_zero,act_one,one_smul]
  | succ n ih =>
    rw [pow_succ,act_comp,show actOn A v = a • v from funext h,pow_succ,mul_comm _ a,← smul_smul,
      ← ih]
    simp only [actOn,Pi.smul_apply, Finset.smul_sum, smul_smul,mul_comm a]

theorem act_exp [Nonempty ι] (A : Matrix ι ι ℝ) (v : ι → E) (a : ℝ)
    (h : ∀ x, actOn A v x = a • v x) (x : ι) :
    actOn (exp A) v x = Real.exp a • v x := by
  have hm : HasDerivAt (fun u : ℝ => 1 + u • A) A 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const A).const_add 1
  have hc : HasDerivAt (fun u : ℝ => 1 + u*a) a 0 := by
    simpa only [one_mul] using! ((hasDerivAt_id' (0:ℝ)).mul_const a).const_add 1
  have hv : Continuous (fun P : Matrix ι ι ℝ => actOn P v x) := by
    unfold actOn
    exact continuous_finsetSum _ fun i _ =>
      (Matrix.entryLinearMap ℝ ℝ x i).continuous_of_finiteDimensional.smul
        (continuous_const (y := v i))
  have he := (hv.tendsto _).comp (product_limit hm (by simp))
  rw [Real.exp_eq_exp_ℝ]
  apply tendsto_nhds_unique he
  apply ((product_limit hc (by simp)).smul_const (v x)).congr'
  filter_upwards with n
  exact (act_pow _ _ _ (fun z => by
    rw [act_add,act_one,act_smul,h,smul_smul,add_smul,one_smul]) x n).symm

end Eigen

namespace Walk
variable {X I : Type} [Fintype X] [AddCommGroup X] [Fintype I]
variable (δ : I → X) (τ z : ℝ)

def adj : Matrix X X ℝ :=
  Matrix.of fun x y => ∑ j : Dir I, if near δ x j = y then 1 else 0

def rate (I : Type) [Fintype I] (τ z : ℝ) := τ*(2*Fintype.card I) + z

def B := τ • adj δ - rate I τ z • (1 : Matrix X X ℝ)

omit [Fintype X] in
theorem adj_nn : Entries (adj δ) := fun _ _ =>
  sum_nonneg fun _ _ => by split <;> norm_num

omit [Fintype X] in
theorem adj_t : (adj δ)ᵀ = adj δ := by
  ext x y
  simp only [adj,transpose_apply,Matrix.of_apply,Fintype.sum_prod_type,Fintype.sum_bool,near,offset,
    Bool.false_eq_true,↓reduceIte]
  apply sum_congr rfl
  intro i _
  rw [← sub_eq_add_neg,← sub_eq_add_neg,sub_eq_iff_eq_add,sub_eq_iff_eq_add,
    eq_comm (a := y+δ i),eq_comm (a := x+δ i)]
  exact add_comm ..

omit [Fintype X] in
theorem B_symm : (B δ τ z).IsSymm := by
  simp only [IsSymm,B,transpose_sub,transpose_smul,adj_t,transpose_one]

omit [Fintype X] in
theorem B_metzler (hτ : 0 ≤ τ) : Metzler (B δ τ z) := by
  apply ((Metzler.of_entries (adj_nn δ)).smul hτ).sub_diag
  intro i j h
  simp [h]

theorem adj_act {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : X → E) (x : X) :
    actOn (adj δ) v x = ∑ j : Dir I, v (near δ x j) := by
  simp only [actOn,adj,Matrix.of_apply,sum_smul,ite_smul,one_smul,zero_smul]
  rw [sum_comm]
  simp

theorem B_act {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : X → E) (x : X) :
    actOn (B δ τ z) v x =
    τ • (∑ j : Dir I, v (near δ x j)) - rate I τ z • v x := by
  rw [B, sub_eq_add_neg, ← neg_smul, act_add,act_smul,act_smul,adj_act,act_one,neg_smul,
    sub_eq_add_neg]

theorem B_mass (x : X) : ∑ y, exp (B δ τ z) x y = Real.exp (-z) := by
  have h (x : X) : actOn (B δ τ z) (fun _ => (1:ℝ)) x = (-z) • (1:ℝ) := by
    rw [B_act, sum_const,card_univ,dir_card]
    simp only [nsmul_eq_mul,smul_eq_mul,rate,Nat.cast_mul,Nat.cast_ofNat]
    ring
  simpa only [actOn,smul_eq_mul,mul_one] using act_exp _ _ _ h x

theorem B_col (y : X) : ∑ x, exp (B δ τ z) x y = Real.exp (-z) := by
  have e := (B_symm δ τ z).exp.eq
  conv_lhs => arg 2; ext x; rw [← e,transpose_apply]
  exact B_mass δ τ z y

end Walk
end AH
