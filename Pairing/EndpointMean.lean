module

public import Pairing.StripTrace
import Pairing.TraceBoard
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two-time means of many-body operators over a subprobability -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.GibbsTrace

variable {ι α : Type} [Fintype ι] [Fintype α]
  {Q : SqR ι} {p : α → ℝ} {f : α → SqR ι}
  {c β s : ℝ}


def meanOp (p : α → ℝ) (f : α → SqR ι) := ∑ i, p i • f i
def secondOp (p : α → ℝ) (f : α → SqR ι) := meanOp p (fun i => (f i)ᵀ * f i)

omit [Fintype ι] in
theorem meanOp_t (p : α → ℝ) (f : α → SqR ι) :
    (meanOp p f)ᵀ = meanOp p (fun i => (f i)ᵀ) := by
  simp only [meanOp,transpose_sum,transpose_smul]

theorem secondOp_symm (p : α → ℝ) (f : α → SqR ι) :
    (secondOp p f)ᵀ = secondOp p f := by
  simp only [secondOp,meanOp_t,transpose_mul,transpose_transpose]

theorem trace_bilinear (A B : SqR ι) (p : α → ℝ) (f : α → SqR ι) :
    (A * (meanOp p f)ᵀ * B * meanOp p f).trace =
      ∑ i, p i * ∑ j, p j * (A * (f i)ᵀ * B * f j).trace := by
  rw [meanOp_t]
  conv_lhs =>
    arg 1
    arg 1
    simp only [meanOp,Finset.mul_sum,Finset.sum_mul,Matrix.smul_mul,Matrix.mul_smul]
  rw [Finset.sum_mul,trace_sum]
  apply sum_congr rfl
  intro i _
  rw [Matrix.smul_mul,trace_smul]
  simp only [meanOp,Finset.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,smul_eq_mul]

omit [Fintype α] in
theorem middle_pair (hQ : Qᵀ = Q) (c : ℝ) (A B : SqR ι) :
    2*c * (Q*Aᵀ*Q*B).trace ≤
      (Q*(Aᵀ*A)*Q*(Bᵀ*B)).trace + c^2 * (Q*Q).trace := by
  have h := Board.schwarz (B*Q*Aᵀ) (c • Q)
  rw [transpose_smul,hQ,transpose_mul,transpose_transpose,transpose_mul,hQ,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,
    trace_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul] at h
  rw [show (B*Q*Aᵀ*Q).trace = (Q*Aᵀ*Q*B).trace by
        rw [← trace_mul_comm B]; simp only [mul_assoc],
      show (B*Q*Aᵀ*(A*(Q*Bᵀ))).trace = (Q*(Aᵀ*A)*Q*(Bᵀ*B)).trace by
        simp only [mul_assoc]; rw [trace_mul_comm B]; simp only [mul_assoc]] at h
  linarith only [h]

omit [Fintype α] in
theorem middle_close (hQ : Qᵀ = Q) {B : SqR ι} (hB : Bᵀ = B) :
    (Q*B*Q*B).trace ≤ (Q*Q*(B*B)).trace := by
  have h := Board.schwarz (Q*B) (Q*B)
  rw [transpose_mul,hB,hQ,trace_mul_comm (B*Q) (Q*B),
    show (Q*B*(B*Q)).trace = (Q*Q*(B*B)).trace by
      rw [← mul_assoc,trace_mul_cycle]; simp only [mul_assoc],
    ← mul_assoc (Q*B)] at h
  linarith only [h]

theorem middle_mean (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i ≤ 1)
    (hQ : Qᵀ = Q) (c : ℝ) (f : α → SqR ι) :
    2*c * (Q*(meanOp p f)ᵀ*Q*meanOp p f).trace ≤
      (Q*Q*(secondOp p f * secondOp p f)).trace + c^2 * (Q*Q).trace := by
  have hn : 0 ≤ (Q*Q).trace := by
    have hn := trace_square Q
    rw [hQ] at hn
    rw [hn]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hc : 0 ≤ c^2 * (Q*Q).trace := by positivity
  have h := middle_close hQ (secondOp_symm p f)
  apply le_trans _ (add_le_add_left h _)
  rw [trace_bilinear]
  conv_rhs =>
    lhs
    arg 1
    arg 1
    arg 1
    arg 2
    rw [← secondOp_symm p f]
  rw [secondOp,trace_bilinear]
  simp only [transpose_mul,transpose_transpose]
  refine le_trans ?_ (add_le_add_right
    (show (∑ i, p i) * ((∑ i, p i) * (c^2 * (Q*Q).trace)) ≤ c^2 * (Q*Q).trace from
      (mul_le_of_le_one_left (mul_nonneg (sum_nonneg (fun i _ => hp i)) hc) hm).trans
        (mul_le_of_le_one_left hc hm)) _)
  rw [sum_mul,sum_mul,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_add,mul_left_comm, mul_sum,← sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (hp i)
  apply sum_le_sum
  intro j _
  rw [← mul_add,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (middle_pair hQ _ _ _) (hp j)

end AH.GibbsTrace
