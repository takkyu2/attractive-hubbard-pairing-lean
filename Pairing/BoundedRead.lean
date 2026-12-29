module

public import Pairing.WeightedRows
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Resolvent action on a rectangular source; changing selected columns -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Wick.Rows
open GibbsTrace

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] {A B : SqR ι} {v b : ι → ℝ} {q : ℝ}

theorem read (h : Rows B v b q) (ha : Controls A B) {Y : Matrix ι κ ℝ} {f : κ → ℝ}
    (hf : ∀ j, 0 ≤ f j) (hy : ∀ i j, |Y i j| ≤ v i * f j) (i : ι) (j : κ) :
    |((1 + A)⁻¹ * Y) i j| ≤ 2 * v i * f j := by
  let R := (1 + A)⁻¹ * Y
  have he : R + A * R = Y := by
    unfold R
    have hz := Matrix.mul_nonsing_inv _ (h.resolves.unit ha)
    have hd := congrArg (fun M : SqR ι => M * Y) hz
    simpa only [Matrix.mul_assoc,Matrix.add_mul,Matrix.one_mul] using hd
  have hc : Controls R (R.map abs) := fun _ _ => le_rfl
  apply sub_nonpos.mp
  refine h.resolves.contract h.pos (fun k => |R k j| - 2 * v k * f j) ?_ i
  intro k
  have hd := (ha.mul hc) k j
  have hz : |R k j| ≤ v k * f j + ∑ l, B k l * |R l j| := by
    have ht := abs_sub (Y k j) ((A*R) k j)
    rw [← Matrix.sub_apply,← eq_sub_of_add_eq he] at ht
    exact ht.trans (add_le_add (hy k j) hd)
  have hm : ∑ l, B k l * (2 * v l * f j) ≤ v k * f j := by
    calc
      _ = (∑ l, B k l * v l) * (2 * f j) := by
        rw [Finset.sum_mul]
        exact sum_congr rfl fun l _ => by ring
      _ ≤ q * v k * (2*f j) := mul_le_mul_of_nonneg_right (h.total k)
        (mul_nonneg (by norm_num) (hf j))
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_right h.small (mul_nonneg (h.pv k).le (hf j))]
  simp only [mul_sub,sum_sub_distrib]
  linarith only [hz,hm]

theorem shift_log (h : Rows B v b q) (X Y : SqR ι)
    (ht : ∀ t ∈ Set.Icc (0:ℝ) 1, Controls (X + t • Y) B)
    {f : ι → ℝ} (hf : ∀ j, 0 ≤ f j) (hy : ∀ i j, |Y i j| ≤ v i * f j) :
    |Real.log (1+X+Y).det - Real.log (1+X).det| ≤ 2 * ∑ j, v j * f j := by
  let F (s : ℝ) := Real.log (1 + X + s • Y).det
  let g (s : ℝ) := ((1 + X + s • Y)⁻¹ * Y).trace
  have hh (s) (hs : s ∈ Set.Icc (0:ℝ) 1) : HasDerivAt F (g s) s :=
    segment_deriv _ _ _ (by rw [add_assoc]; exact h.nonsingular (ht s hs))
  obtain ⟨t,hj,he⟩ := exists_hasDerivAt_eq_slope F g zero_lt_one
    (fun s hs => (hh s hs).continuousAt.continuousWithinAt)
    (fun s hs => hh s (Set.Ioo_subset_Icc_self hs))
  simp only [F,g,one_smul,zero_smul,add_zero,sub_zero,div_one] at he
  rw [← he,add_assoc,Matrix.trace,Finset.mul_sum]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  exact h.read (ht t (Set.Ioo_subset_Icc_self hj)) hf hy i i

end AH.Wick.Rows
