module

public import Pairing.FaceRead
import Mathlib.Tactic.Positivity

/-! # Weighted approximation uniform in the position of the inserted test -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census.Face
open GibbsTrace Records Wire

open Filter Topology
open scoped Kronecker Matrix.Norms.Operator

variable {ι α σ : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
  {n m : ℕ} (a : Coord n)

variable [Nonempty ι]

theorem weighted_end (B : SqR ι) (T S : α → SqR ι) {b : ℝ} (hb : 0 ≤ b)
    (hT : ∑ a, ‖T a‖ ≤ 1+b/(n:ℝ)) (hS : ∑ a, ‖S a‖ ≤ 1+b/(n:ℝ))
    (f : (Fin n → α) → ℝ) (hf : ∀ R, |f R| ≤ 1) :
    |(∑ R, f R * (atWord (fun _ => T) R * B).trace) -
        ∑ R, f R * (atWord (fun _ => S) R * B).trace| ≤
      ((n:ℝ) * ∑ a, ‖T a - S a‖) * (traceNorm ι * ‖B‖ * Real.exp b) := by
  have h := word_error (fun _ : Fin n => T) (fun _ => S) (fun _ => 1+b/(n:ℝ))
    (d := fun _ => ∑ a, ‖T a - S a‖) (fun _ => le_add_of_nonneg_right (by positivity))
    (fun _ => hT) (fun _ => hS) (fun _ => by positivity) (fun _ => le_rfl)
  simp only [sum_const,prod_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [← sum_sub_distrib,mul_left_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left (Real.one_add_div_pow_le_exp
      ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans hb)) (by positivity))) (mul_nonneg traceNorm_pos.le (norm_nonneg _)))
  rw [Finset.mul_sum]
  apply le_trans (abs_sum_le_sum_abs ..)
  apply sum_le_sum
  intro R _
  rw [← mul_sub,abs_mul,← trace_sub,← sub_mul,← Real.norm_eq_abs (trace _)]
  rw [mul_assoc (traceNorm ι),mul_comm ‖B‖]
  apply (mul_le_of_le_one_left (norm_nonneg _) (hf R)).trans
  have ht : ∀ A : SqR ι, ‖A.trace‖ ≤ traceNorm ι * ‖A‖ :=
    (traceLinearMap ι ℝ ℝ).toContinuousLinearMap.bound.choose_spec.2
  exact (ht _).trans (mul_le_mul_of_nonneg_left (norm_mul_le ..) traceNorm_pos.le)

theorem error (P : ι → Prop) (T S : α → SqR ι) {b : ℝ} (hb : 0 ≤ b)
    (hT : ∑ x, ‖T x‖ ≤ 1+b/(side n:ℝ)) (hS : ∑ x, ‖S x‖ ≤ 1+b/(side n:ℝ))
    (f : (Fin (side n) → α) → ℝ) (hf : ∀ R, |f R| ≤ 1) :
    |(∑ R, f R * clip a P (T ∘ R ∘ (zIndex n).symm)) -
        ∑ R, f R * clip a P (S ∘ R ∘ (zIndex n).symm)| ≤
      ((side n:ℝ) * ∑ x, ‖T x - S x‖) * (traceNorm ι * ‖proj P‖ * Real.exp b) := by
  let e := toLast ((zIndex n).symm a)
  let h := e.arrowCongr (Equiv.refl α)
  simp only [clip_word]
  rw [← sum_sub_distrib,← Equiv.sum_comp h,sum_sub_distrib]
  simp only [h,e,Equiv.arrowCongr_apply,Function.comp_def,Equiv.refl_apply,
    Equiv.symm_apply_apply]
  simpa only [h,e,Function.comp_def] using! weighted_end (proj P) T S hb hT hS (f ∘ h) (fun _ => hf _)

end AH.Census.Face
