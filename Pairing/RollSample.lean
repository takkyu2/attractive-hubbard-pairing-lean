module

public import Pairing.RollDraw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact return to unnormalized path weights after extending the potential -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Roll
open Function

variable {I A X E : Type} [Fintype I] [Fintype A] [Fintype X] [Fintype E]
  {a : I × I → ℝ} {U : Finset I → ℝ} {S R T : Finset I}
  {i j : I} {W : I → A → X → ℝ} {G : Graph I A X E}
  {V : (I → A) → (I → X) → Finset I → ℝ}
  {l : I → A} {f : I → X}

variable [Nonempty X]

omit [Fintype A] in
theorem pay_each (h : ∀ i a x, 0 ≤ W i a x) (l : I → A) (f : I → X) :
    (∏ i, ∑ x, W i (l i) x) * law (fun i => draw (W i (l i))) f =
    law (fun i => W i (l i)) f := by
  rw [law,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => weight_draw (h i _) _

omit [Fintype A] in
theorem integrate (h : ∀ i a x, 0 ≤ W i a x) (l : I → A)
    (F : (I → X) → ℝ) :
    (∏ i, ∑ x, W i (l i) x) * mean (fun i => draw (W i (l i)))
      (fun f => G.tiltFactor (supported W V) l f * F f) =
      mean (fun i => W i (l i)) (fun f => G.tiltFactor V l f * F f) := by
  rw [mean,mean,mul_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [← mul_assoc,pay_each h]
  by_cases he : ∀ i, W i (l i) (f i) ≠ 0
  · rw [Graph.tiltFactor,Graph.tiltFactor,supported_full he]
  push Not at he
  obtain ⟨i,hi⟩ := he
  have hz : law (fun i => W i (l i)) f = 0 := prod_eq_zero (mem_univ i) hi
  rw [hz,zero_mul,zero_mul]

end AH.Roll
