module

public import Pairing.FullMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # A determinant lower bound by the product of row margins -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick
open GibbsTrace

variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : SqR ι)

theorem det_rows :
    |A.det| ≤ ∏ i, ∑ j, |A i j| := by
  rw [← Matrix.det_transpose,Matrix.det_apply',Fintype.prod_sum (fun i j => |A i j|)]
  refine (abs_sum_le_sum_abs ..).trans ?_
  let e (σ : Equiv.Perm ι) : ι → ι := σ
  have hi : Function.Injective e := fun _ _ h => Equiv.ext (congrFun h)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.image e))
    (fun _ _ _ => prod_nonneg fun _ _ => abs_nonneg _))
  rw [Finset.sum_image hi.injOn]
  refine sum_le_sum fun σ _ => le_of_eq ?_
  rw [abs_mul,Finset.abs_prod]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h,e]

def Dominates (r : ι → ℝ) : Prop :=
  ∀ i, r i + ∑ j ∈ univ.erase i, |A i j| ≤ |A i i|

variable {A} {B : ℝ} {r : ι → ℝ}

theorem max_principle (h : Dominates A (fun _ => 1)) (v : ι → ℝ)
    (hv : ∀ i, |(A *ᵥ v) i| ≤ B) (j : ι) : |v j| ≤ B := by
  obtain ⟨i,_,hm⟩ := exists_max_image univ (fun i => |v i|) ⟨j,mem_univ _⟩
  refine (hm j (mem_univ _)).trans ?_
  have he : |∑ k ∈ univ.erase i, A i k * v k| ≤
      (∑ k ∈ univ.erase i, |A i k|)*|v i| := by
    rw [Finset.sum_mul]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hm k (mem_univ k)) (abs_nonneg _)
  have hs : A i i * v i = (A *ᵥ v) i - ∑ k ∈ univ.erase i, A i k*v k := by
    rw [eq_sub_iff_add_eq,add_comm]
    exact sum_erase_add _ _ (mem_univ _)
  have hx := (abs_sub _ _).trans (add_le_add (hv i) he)
  rw [← hs,abs_mul] at hx
  linarith only [hx,mul_le_mul_of_nonneg_right (h i) (abs_nonneg (v i))]

theorem dominated_unit (h : Dominates A (fun _ => 1)) : IsUnit A.det := by
  rw [isUnit_iff_ne_zero]
  intro ha
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr ha
  apply hv
  funext i
  exact abs_nonpos_iff.mp (max_principle h v (B := 0) (by simp [he]) i)

theorem dominated_inv (h : Dominates A (fun _ => 1)) (i : ι) :
    ∑ j, |A⁻¹ i j| ≤ 1 := by
  let w (j : ι) : ℝ := if 0 ≤ A⁻¹ i j then 1 else -1
  have he : (A⁻¹ *ᵥ w) i = ∑ j, |A⁻¹ i j| := by
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : 0 ≤ A⁻¹ i j
    · simp [w,hj,abs_of_nonneg hj]
    simp [w,hj,abs_of_neg (lt_of_not_ge hj)]
  rw [← he]
  refine (le_abs_self _).trans (max_principle h _ ?_ i)
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (dominated_unit h),Matrix.one_mulVec]
  intro j
  unfold w
  split <;> simp

theorem dominated_det (h : Dominates A (fun _ => 1)) : 1 ≤ |A.det| := by
  have he : |A⁻¹.det| ≤ 1 :=
    (det_rows _).trans ((Finset.prod_le_prod₀ (by intros; positivity)
      (fun i _ => dominated_inv h i)).trans_eq (by simp))
  rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv,abs_inv] at he
  exact (inv_le_one₀ (abs_pos.mpr (isUnit_iff_ne_zero.mp (dominated_unit h)))).mp he

theorem Dominates.det (h : Dominates A r) (hr : ∀ i, 0 < r i) :
    ∏ i, r i ≤ |A.det| := by
  let D := diagonal (fun i => (r i)⁻¹)
  have hm : Dominates (D*A) (fun _ => 1) := by
    intro i
    simp only [D,diagonal_mul,abs_mul,abs_inv,abs_of_pos (hr i),← Finset.mul_sum]
    have he := mul_le_mul_of_nonneg_left (h i) (inv_nonneg.mpr (hr i).le)
    rwa [mul_add,inv_mul_cancel₀ (hr i).ne'] at he
  have ht := dominated_det hm
  have hp : 0 < ∏ i, r i := prod_pos (fun i _ => hr i)
  rw [Matrix.det_mul,abs_mul,Matrix.det_diagonal,prod_inv_distrib,abs_inv,abs_of_pos hp,
    inv_mul_eq_div,le_div_iff₀ hp,one_mul] at ht
  exact ht

end AH.Wick
