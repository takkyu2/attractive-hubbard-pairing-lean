module

public import Pairing.SafeRows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Product change of measure with a quadratic cost -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Census

variable {ι α : Type} [Fintype ι] [Fintype α]

theorem square_cost (P Q f : α → ℝ) (hp : ∀ a, 0 ≤ P a)
    (h : ∀ a, P a = 0 → Q a = 0) {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hf : ∑ a, f a ^ 2 * P a ≤ v^2) (hq : ∑ a, Q a ^ 2 / P a ≤ w^2) :
    ∑ a, f a * Q a ≤ v * w := by
  let s (a) := Real.sqrt (P a)
  have e (a) : s a ^ 2 = P a := Real.sq_sqrt (hp a)
  have he (a) : f a * s a * (Q a / s a) = f a * Q a := by
    by_cases ha : s a = 0
    · simp [ha,h a (by rw [← e,ha]; norm_num)]
    field_simp
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun a => f a * s a) (fun a => Q a / s a)
  simp only [he,mul_pow,div_pow,e] at hc
  have hn := hc.trans (mul_le_mul hf hq
    (sum_nonneg fun a _ => div_nonneg (sq_nonneg _) (hp a)) (sq_nonneg _))
  rw [← mul_pow] at hn
  exact le_of_sq_le_sq hn (mul_nonneg hv hw)

theorem square_product [DecidableEq ι] (P Q : ι → α → ℝ) (r : ι → ℝ)
    (hp : ∀ i a, 0 ≤ P i a) (h : ∀ i a, P i a = 0 → Q i a = 0)
    (hq : ∀ i, ∑ a, Q i a ^ 2 / P i a ≤ r i ^ 2)
    (hr : ∀ i, 0 ≤ r i) (f : (ι → α) → ℝ) {v : ℝ} (hv : 0 ≤ v)
    (hf : ∑ a, f a ^ 2 * ∏ i, P i (a i) ≤ v^2) :
    ∑ a, f a * ∏ i, Q i (a i) ≤ v * ∏ i, r i := by
  apply square_cost (fun a => ∏ i, P i (a i)) _ _ (fun _ => prod_nonneg fun _ _ => hp _ _)
    _ hv (prod_nonneg fun i _ => hr i) hf
  · simp only [← prod_pow,← prod_div_distrib]
    rw [← Fintype.prod_sum (f := fun i a => Q i a ^ 2 / P i a)]
    exact prod_le_prod₀ (fun i _ => sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (hp _ _))
      (fun i _ => hq i)
  intro a ha
  obtain ⟨i,hi,h₀⟩ := prod_eq_zero_iff.mp ha
  exact prod_eq_zero hi (h _ _ h₀)

end AH.Census
