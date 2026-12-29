module

public import Pairing.ProjectedAccess
public import Pairing.Comparisons
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Partition the cutoff defect by its row and pay one convolution -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Patch
open GibbsTrace

variable {ι κ τ σ Ω α : Type} [Fintype ι] [Fintype τ] [Fintype σ] [Fintype Ω] [Fintype α]
  {r c : ι → σ} {r' c' : τ → σ} {v w : κ → σ}
  {M M' : SqR σ} {χ : σ → ℝ} {W : SqR Ω} {e : α → Ω}
  {f : σ → Ω} {l p : α → σ → ℝ} {a b H C : ℝ}

def rowBill (B : SqR σ) (f : σ → Ω) (z : Ω) :=
  ∑ i, if f i = z then ∑ j, |B i j| else 0

theorem split_row (B : SqR σ) (f : σ → Ω) (g : Ω → ℝ) :
    (∑ i, ∑ j, g (f i) * |B i j|) = ∑ z, g z * rowBill B f z := by
  simp only [rowBill,Finset.mul_sum,mul_ite,mul_zero]
  rw [sum_comm (s := univ) (t := univ) (f := fun z i => if f i = z then ∑ j, g z * |B i j| else 0)]
  simp

theorem weighted_row (h : Profile W C) {B : SqR σ} (hb : ∀ z, rowBill B f z ≤ b)
    (ha : 0 ≤ a) (hb' : 0 ≤ b) (u v : Ω) :
    (∑ i, ∑ j, (a * (W u (f i) * W (f i) v)) * |B i j|) ≤ a*b*C * W u v := by
  rw [split_row B f (fun z => a * (W u z * W z v))]
  have he : (∑ z, a * (W u z * W z v) * b) = a*b * (W*W) u v := by
    rw [Matrix.mul_apply,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  refine le_trans (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hb z)
    (mul_nonneg ha (mul_nonneg (h.nn.pos _ _) (h.nn.pos _ _)))) ?_
  rw [he,mul_assoc (a*b)]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h.convolution u v)) (mul_nonneg ha hb')

theorem focus {G : SqR ι} {K : SqR τ} {B : SqR σ} {x : ι} {y : τ}
    (hr : Function.Injective r) (hc : Function.Injective c')
    (h : Profile W C) (hb : ∀ z, rowBill B f z ≤ b)
    (ha : 0 ≤ a) (hb' : 0 ≤ b) (u v : Ω)
    (hd : ∀ i j, B (r i) (c' j) ≠ 0 →
      |G x i| * |K j y| ≤ a * (W u (f (r i)) * W (f (r i)) v)) :
    |(G * B.submatrix r c' * K) x y| ≤ a*b*C * W u v := by
  let F (i j : σ) := (a * (W u (f i) * W (f i) v)) * |B i j|
  have hf (i j) : 0 ≤ F i j := mul_nonneg (mul_nonneg ha
    (mul_nonneg (h.nn.pos _ _) (h.nn.pos _ _))) (abs_nonneg _)
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  apply le_trans _ (weighted_row h hb ha hb' u v)
  refine le_trans ?_ (part_sum hr (f := fun i => ∑ j, F i j) fun i => sum_nonneg fun j _ => hf i j)
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  rw [Matrix.mul_apply,Finset.mul_sum]
  apply le_trans _ (part_sum hc (f := F (r i)) (hf _))
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => ?_)
  rw [Matrix.submatrix_apply,abs_mul,abs_mul,← mul_assoc,mul_right_comm]
  by_cases he : B (r i) (c' j) = 0
  · simp [F,he]
  exact mul_le_mul_of_nonneg_right (hd i j he) (abs_nonneg _)

end AH.Wick.Patch
