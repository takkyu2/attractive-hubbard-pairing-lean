module

public import Pairing.TileGauge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The derivative of the residual determinant costs only the mass of the links -/

@[expose] public section
noncomputable section
open Classical Matrix Finset Filter Topology
namespace AH.Wick.Flux
open GibbsTrace

variable {ι κ σ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

variable {A R B : SqR ι} {a b u : ℝ}

def bill (R : SqR ι) (i : ι) := ∑ j, |R j i|
def cost (R : SqR ι) := ∑ i, bill R i

omit [DecidableEq ι] in
theorem bill_nn (R : SqR ι) (i : ι) : 0 ≤ bill R i := sum_nonneg fun _ _ => abs_nonneg _

omit [DecidableEq ι] in
theorem bill_bound {G : SqR ι} {i : ι} (D : SqR ι) (hu : 0 ≤ u) (k : ι)
    (h : ∀ j, |G i j| * |D j k| * u ≤ a * |R j k|) :
    |(G * D) i k| * u ≤ a * bill R k := by
  rw [Matrix.mul_apply]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) hu).trans ?_
  rw [Finset.sum_mul,bill,Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact h j

theorem one_edge {G : SqR ι} (D : SqR ι) (i : ι) (hu : 0 ≤ u)
    {s : ℝ} (hs : |s| ≤ 1)
    (h : ∀ j k, |G i j| * |D j k| * u ≤ a * |R j k|)
    (hg : ∀ j k, |G j k| ≤ b) :
    |(G * D * (1 - s • (G * R))) i i| * u ≤
      (a + (a * cost R) * b) * bill R i := by
  have hb (k : ι) : |(G * R) k i| ≤ b * bill R i := by
    simpa only [mul_one] using bill_bound (G := G) (i := k) (a := b) (R := R) R zero_le_one i
      (fun j => by rw [mul_one]; exact mul_le_mul_of_nonneg_right (hg k j) (abs_nonneg _))
  rw [Matrix.mul_sub,mul_one,Matrix.mul_smul,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    add_mul]
  refine (mul_le_mul_of_nonneg_right (abs_sub ..) hu).trans ?_
  rw [add_mul]
  refine add_le_add (bill_bound D hu i (fun j => h j i)) ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) hs) hu).trans ?_
  rw [Matrix.mul_apply]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) hu).trans ?_
  rw [Finset.sum_mul,cost,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [abs_mul,mul_right_comm,mul_assoc _ b]
  exact mul_le_mul (bill_bound D hu k fun j => h j k) (hb k)
    (abs_nonneg _) ((mul_nonneg (abs_nonneg _) hu).trans (bill_bound D hu k fun j => h j k))

theorem current_error (h : A.det ≠ 0)
    (hr : ∀ t ∈ Set.Icc (0:ℝ) 1, (A+t • R).det ≠ 0)
    {f g : ι → ℝ} (h₀ : shift A B f g = 0) (D : SqR ι)
    (hu : 0 ≤ u) (ha : 0 ≤ a)
    (w : SqR ι) (hw : ∀ i j, 1 ≤ w i j)
    (hg : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ i j, |(A+t • R)⁻¹ i j| * w i j ≤ b)
    (hd : ∀ i, ∃ q p, shift A B q p = 0 ∧ ∀ j k,
      |shift (A+R) D q p j k| * u ≤ w i j * (a * |R j k|)) :
    |observe (A+R) D - ((∑ i, f i) - (∑ i, g i))| * u ≤
      (b*a + (b*a * cost R) * b) * cost R := by
  obtain ⟨s,hs,v,he,hv⟩ := interior_trace h hr h₀ D
  rw [he]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) hu).trans ?_
  conv_rhs => rhs; unfold cost
  rw [Finset.sum_mul,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨q,p,hq,hf⟩ := hd i
  rw [hv i q p hq]
  refine one_edge _ i hu (by rw [abs_of_pos hs.1]; exact hs.2.le) ?_
    (fun j k => (le_mul_of_one_le_right (abs_nonneg _) (hw j k)).trans (hg s hs j k))
  intro j k
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (hf j k) (abs_nonneg _)).trans ?_
  rw [← mul_assoc, mul_assoc b]
  exact mul_le_mul_of_nonneg_right (hg s hs i j) (by positivity)

end AH.Wick.Flux
