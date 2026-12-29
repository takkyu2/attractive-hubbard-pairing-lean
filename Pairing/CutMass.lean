module

public import Pairing.ChartCut
public import Pairing.TileRadius
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Cost of a temporal cut, uniform in the time mesh -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Patch
open GibbsTrace

variable {ι τ : Type} [Fintype ι] [Fintype τ]

def edges (A : Matrix ι τ ℝ) :=
  (univ : Finset (ι × τ)).filter fun a => A a.1 a.2 ≠ 0

theorem volume_bound (A : Matrix ι τ ℝ) {n : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i j, |A i j| ≤ b) (hn : (edges A).card ≤ n) :
    volume A ≤ n*b := by
  have he : volume A = ∑ z ∈ edges A, |A z.1 z.2| := by
    unfold volume
    refine (Fintype.sum_prod_type (fun z : ι × τ => |A z.1 z.2|)).symm.trans ?_
    symm
    apply Fintype.sum_subset
    exact fun i hi => mem_filter.mpr ⟨mem_univ _,abs_ne_zero.mp hi⟩
  rw [he]
  refine (sum_le_sum fun z _ => h z.1 z.2).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hb

end AH.Wick.Patch

namespace AH.Wick.Clock
open Patch GibbsTrace

variable {X ι τ : Type} {n : ℕ} {R : Pins n X}
  {u v : Grid n X} (D : Finset X) (l h : ℕ)

def mask (u : Grid n X) : ℝ := if u.2 ∈ D ∧ l < u.1.val ∧ u.1.val ≤ h then 0 else 1

theorem mask_le (u v : Grid n X) : |mask D l h u - mask D l h v| ≤ 1 := by
  unfold mask; split_ifs <;> norm_num

theorem cut_link (hn : v.1 ≠ 0)
    (he : wall (backbone R) (backbone R) (mask D l h) u v ≠ 0) :
    u.2 = v.2 ∧ u.1.val+1 = v.1.val ∧ u.2 ∈ D ∧ (u.1.val = l ∨ u.1.val = h) ∧
      |wall (backbone R) (backbone R) (mask D l h) u v| ≤ 1 := by
  rw [wall,Matrix.of_apply,mul_comm _ (mask _ _ _ v),← sub_mul] at he ⊢
  obtain ⟨hm,hb⟩ := mul_ne_zero_iff.mp he
  have hm' := sub_ne_zero.mp hm
  obtain ⟨hx,ht⟩ := previous hn hb
  have hv : u.1.val+1 = v.1.val := ht.resolve_left (fun ht' => hm' (congrArg _ (Prod.ext ht' hx)))
  have hu : u.2 ∈ D := by
    by_contra hy
    apply hm'
    simp [mask,← hx,hy]
  refine ⟨hx,hv,hu,?_,?_⟩
  · unfold mask at hm'
    rw [← hx] at hm'
    simp only [hu,true_and] at hm'
    split_ifs at hm' <;> first | contradiction | omega
  rw [abs_mul]
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (mask_le _ _ _ _ _))
  obtain ⟨i,x⟩ := u
  obtain ⟨j,y⟩ := v
  change x = y at hx
  subst y
  have hij : i ≠ j := by change i.val+1 = j.val at hv; omega
  simp only [backbone,Matrix.of_apply,free_between (j,x) hv,spike,Prod.mk.injEq,hij,
    false_and,ite_false,ite_true]
  split_ifs <;> norm_num

end AH.Wick.Clock
