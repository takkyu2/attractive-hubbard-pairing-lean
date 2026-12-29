module

public import Pairing.Veil
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # An exact determinant for the interaction of two changes in disjoint interiors -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Patch
open GibbsTrace

variable {κ : Type} [Fintype κ] [DecidableEq κ] {A B Q : SqR κ}
  {a b : ℝ} {l r u v : κ → ℝ}

def interaction (A B : SqR κ) := -(((1+A)⁻¹-1)*((1+B)⁻¹-1))

theorem inter_id (ha : IsUnit (1+A).det) (hb : IsUnit (1+B).det) :
    1+A+B = (1+A)*(1+interaction A B)*(1+B) := by
  have he : (1+A)*((1+A)⁻¹-1) = -A := by
    rw [Matrix.mul_sub,Matrix.mul_nonsing_inv _ ha,Matrix.mul_one]; abel
  have hf : ((1+B)⁻¹-1)*(1+B) = -B := by
    rw [Matrix.sub_mul,Matrix.nonsing_inv_mul _ hb,Matrix.one_mul]; abel
  rw [interaction,← sub_eq_add_neg,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc _ (_ - 1),
    he,Matrix.sub_mul,Matrix.mul_assoc (-A),hf,neg_mul_neg,Matrix.mul_add,Matrix.mul_one,
    Matrix.add_mul,Matrix.one_mul]
  abel

omit [DecidableEq κ] in
theorem twin_product :
    ((2:ℝ) • (veil l r a*Q)) * ((2:ℝ) • (veil u v b*Q)) =
      veil l v (4*a*b*tension u r Q)*Q := by
  ext i j
  rw [Matrix.mul_apply,veil_entry,tension,Finset.mul_sum _ _ (4*a*b),Finset.sum_mul,Finset.sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,veil_entry,veil_entry]
  ring

theorem thin_change (ha : Controls A (veil l r a*Q)) (hl : 2*(a*tension l r Q) ≤ 1) :
    IsUnit (1+A).det ∧ Controls ((1+A)⁻¹-1) ((2:ℝ) • (veil l r a*Q)) := by
  obtain ⟨hw,hv,_⟩ := veil_small l r a Q ha.pos hl
  exact ⟨hw.unit ha,(hw.update ha).mono hv⟩

theorem mixed_change
    (ha : Controls A (veil l r a*Q)) (hl : 2*(a*tension l r Q) ≤ 1)
    (hb : Controls B (veil u v b*Q)) (hu : 2*(b*tension u v Q) ≤ 1)
    (hs : 8*a*b*tension u r Q*tension l v Q ≤ 1) :
    IsUnit (1+A+B).det ∧
    |Real.log (1+A+B).det - Real.log (1+A).det - Real.log (1+B).det| ≤
      8*a*b*tension u r Q*tension l v Q := by
  obtain ⟨hA,he⟩ := thin_change ha hl
  obtain ⟨hB,hf⟩ := thin_change hb hu
  have ht := (he.mul hf).neg
  rw [twin_product] at ht
  obtain ⟨hw,_,hv⟩ := veil_small _ _ _ _ ht.pos (by linarith only [hs])
  have hn : IsUnit (1+interaction A B).det := hw.unit ht
  rw [inter_id hA hB,Matrix.det_mul,Matrix.det_mul]
  refine ⟨(hA.mul hn).mul hB,?_⟩
  rw [Real.log_mul (hA.mul hn).ne_zero hB.ne_zero,Real.log_mul hA.ne_zero hn.ne_zero,
    show ∀ x y z : ℝ, x + y + z - x - z = y by intros; ring]
  exact (hw.log ht).trans (hv.trans_eq (by ring))

end AH.Wick.Patch
