module

public import Pairing.EndpointMean
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A one-sided time strip controlled by two diagonal moments -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.GibbsTrace

variable {ι α : Type} [Fintype ι] [Fintype α]
  {Q : SqR ι} {p : α → ℝ} {f : α → SqR ι}
  {c β s : ℝ}

variable [DecidableEq ι] [Nonempty ι] {T : SqR ι}

omit [Nonempty ι] in
theorem ev_mean (T : SqR ι) (β : ℝ) (p : α → ℝ) (f : α → SqR ι) :
    ev T β (meanOp p f) = ∑ i, p i * ev T β (f i) := by
  simp only [meanOp,ev_sum,ev_smul]

theorem first_moment (ht : T.IsSymm) (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i ≤ 1)
    (β : ℝ) (f : α → SqR ι) :
    ev T β ((meanOp p f)ᵀ * meanOp p f) ≤ ev T β (secondOp p f) := by
  let A := meanOp p f
  have h : 2 * ev T β (Aᵀ * A) ≤ ev T β (secondOp p f) +
      (∑ i, p i) * ev T β (Aᵀ * A) := by
    conv_lhs =>
      rhs
      arg 3
      rhs
      unfold A meanOp
    rw [Finset.mul_sum,ev_sum,secondOp,ev_mean,Finset.mul_sum,Finset.sum_mul,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [Matrix.mul_smul,ev_smul,mul_left_comm,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hp i)
    have h := ev_square ht β (f i-A)
    rw [transpose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,ev_sub,ev_sub,ev_sub,
      ← ev_t ht β ((f i)ᵀ*A),transpose_mul,transpose_transpose] at h
    linarith only [h]
  linarith only [h,mul_le_of_le_one_left (ev_square ht β A) hm]

theorem half_moment (ht : T.IsSymm) (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i ≤ 1)
    (hc : 0 < c) (h : ev T β (secondOp p f * secondOp p f) ≤ c^2) :
    twoTime T β (meanOp p f)ᵀ (meanOp p f) (β/2) ≤ c := by
  have hz := total_pos ht.eq β
  have hh := middle_mean hp hm (thermal_symm ht.eq (β/2)) c f
  rw [← thermal_add ht.eq,add_halves] at hh
  rw [twoTime,show β-β/2=β/2 by ring,div_le_iff₀ hz]
  rw [ev_eq,div_le_iff₀ hz] at h
  apply le_of_mul_le_mul_left _ (show 0 < 2*c by positivity)
  unfold total at *
  linarith only [hh,h]

theorem half_comparison (ht : T.IsSymm) (hs : s ∈ Set.Icc 0 (β/2)) (A : SqR ι) :
    twoTime T β Aᵀ A s ≤ ev T β (Aᵀ*A) + twoTime T β Aᵀ A (β/2) := by
  obtain ⟨U,E,hu,he⟩ := split_real ht.eq
  rw [← twoTime_zero, twoTime_form hu he,twoTime_form hu he,twoTime_form hu he,← add_div]
  apply div_le_div_of_nonneg_right _ (total_pos ht.eq β).le
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by rw [specPair,transpose_transpose]; exact mul_self_nonneg _)
  simp only [weight,← Real.exp_add]
  rcases le_total (E i) (E j) with h|h
  · apply le_add_of_le_of_nonneg _ (Real.exp_pos _).le
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left h hs.1])
  apply le_add_of_nonneg_of_le (Real.exp_pos _).le
  exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hs.2)])

theorem mean_strip (ht : T.IsSymm) (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i ≤ 1)
    (hc : 0 < c) (h₁ : ev T β (secondOp p f) ≤ c)
    (h₂ : ev T β (secondOp p f * secondOp p f) ≤ c^2) (hs : s ∈ Set.Icc 0 (β/2)) :
    twoTime T β (meanOp p f)ᵀ (meanOp p f) s ≤ 2*c := by
  rw [two_mul]
  exact (half_comparison ht hs _).trans <| add_le_add
    ((first_moment ht hp hm _ _).trans h₁) (half_moment ht hp hm hc h₂)

omit [Nonempty ι] in
theorem mean_readout (T : SqR ι) (β s : ℝ) (p : α → ℝ) (f : α → SqR ι) :
    twoTime T β (meanOp p f)ᵀ (meanOp p f) s =
    ∑ i, p i * ∑ j, p j * twoTime T β (f i)ᵀ (f j) s := by
  simp only [twoTime,trace_bilinear,Finset.sum_div,mul_div_assoc]

end AH.GibbsTrace
