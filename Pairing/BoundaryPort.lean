module

public import Pairing.Interior
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # The full inverse, including the clamped endpoint column -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Clock
open GibbsTrace

theorem Piece.all_bound {r : ℝ} {p : Piece} (hr : 1 ≤ r) (h : regular r p)
    (i j : p.Port) : |p.core⁻¹ i j| ≤ r^2 := by
  have h₀ : 1 ≤ r^2 := by nlinarith only [hr]
  by_cases hj : p.internal j
  · exact (inv_bound hr h i j hj).trans (by split <;> simp [h₀])
  cases p with
  | quiet n u => exact (hj trivial).elim
  | @move m n H =>
    obtain ⟨hh,hp,_,hl⟩ := h
    change Joined m n at i j
    cases j with
    | inl j => exact (hj trivial).elim
    | inr j =>
      change ¬ j ≠ Fin.last n at hj
      obtain rfl := not_not.mp hj
      change |(unitMove H)⁻¹ i (Sum.inr (Fin.last n))| ≤ _
      rw [move_inv H hp.ne',corner,Matrix.one_apply_eq,
        show ∀ a : ℝ, a + a * (-overlap H + 1) / overlap H = a / overlap H by
          intro a; field_simp; ring]
      cases i with
      | inl i =>
        rw [resol,fromBlocks_apply₁₂,Matrix.neg_apply,neg_div,abs_neg,
          abs_of_nonneg (fraction H hh hp i _).1]
        exact (fraction H hh hp i _).2.trans h₀
      | inr i =>
        simp only [resol,fromBlocks_apply₂₂,past,Matrix.of_apply,Fin.le_last,ite_true]
        rw [abs_of_pos (by positivity)]
        exact (div_le_iff₀ hp).mpr hl

variable {σ α : Type} [Fintype σ] [LinearOrder σ] [Fintype α] [LinearOrder α]
  {P : σ → Piece} {x y : α → Ports P} {w : α → ℝ} {S : Finset α} {r p : ℝ}

def height (P : σ → Piece) (r : ℝ) (i : Ports P) := if (P i.1).shortage i.2 then r else 1

namespace Ordered

variable (h : Ordered P x y w S r p)
include h

theorem weighted_entry (i : Ports P) (k : α) :
    |(basic P)⁻¹ i (y k)| * |w k| * height P r (x k) ≤
      r * height P r i * price P x y w r k := by
  have hh := cross_bound P h.pieces h.large i (y k) (h.internal k)
  have hr := h.large
  have hz : 0 < r := by linarith only [hr]
  have hv (z : Ports P) : 1 ≤ height P r z ∧ height P r z ≤ r := by
    unfold height; split <;> simp [hr]
  have hm : height P r (x k) = factor (impacted P x) r k := by
    simp [height,factor,impacted]
  by_cases hc : (P i.1).shortage i.2 ∧ (P (y k).1).excess (y k).2
  · rw [ite_eq_left hc] at hh
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (abs_nonneg _))
      (zero_le_one.trans (hv _).1)).trans_eq ?_
    have he : k ∈ enhanced P y := mem_filter.mpr ⟨mem_univ _,hc.2⟩
    rw [hm,show height P r i = r from ite_eq_left hc.1]
    simp only [price,mass,factor,mem_inter,he,and_true]
    ring
  rw [ite_eq_right hc] at hh
  calc
    _ ≤ 1 * |w k| * r := mul_le_mul
      (mul_le_mul_of_nonneg_right hh (abs_nonneg _)) (hv _).2
      (zero_le_one.trans (hv _).1) (by positivity)
    _ = r * |w k| := by ring
    _ ≤ _ := mul_le_mul (le_mul_of_one_le_right hz.le (hv i).1)
      (mass_ge _ _ w r hr k) (abs_nonneg _) (mul_nonneg hz.le (zero_le_one.trans (hv i).1))

theorem equation (i j : Ports P) :
    (interior P x y w)⁻¹ i j = (basic P)⁻¹ i j -
      ∑ k, (basic P)⁻¹ i (y k) * w k * (interior P x y w)⁻¹ (x k) j := by
  let A := interior P x y w
  have hf := mul_nonsing_inv A (isUnit_iff_ne_zero.mpr (ordered_log P x y w S h).1)
  have he := congrArg (fun M : SqR (Ports P) => (basic P)⁻¹ * M) hf
  change (basic P)⁻¹ * ((basic P + _ * gather x) * A⁻¹) = (basic P)⁻¹ * 1 at he
  rw [← Matrix.mul_assoc,Matrix.mul_add,nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (basic_nz P h.pieces)),Matrix.add_mul,one_mul,mul_one,
    ← Matrix.mul_assoc _ _ (gather x),Matrix.mul_assoc _ (gather x),
    ← Matrix.mul_assoc _ _ (diagonal w)] at he
  have he' := congrArg (fun M : SqR (Ports P) => M i j) (eq_sub_of_add_eq he)
  rw [Matrix.sub_apply,Matrix.mul_apply] at he'
  simpa only [Matrix.mul_diagonal,mul_scatter,gather_mul] using he'

end Ordered
end AH.Wick.Clock
