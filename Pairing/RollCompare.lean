module

public import Pairing.RollFee
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Changing one candidate trajectory in the presence of a bounded logarithmic error -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Roll
open Function

variable {I A Ω E : Type} [Fintype I] [Fintype A] [Fintype Ω]
    {p : I → Ω → ℝ} {W : (I → Ω) → ℝ} {q : ℝ}

variable {r : I → A → Ω → ℝ} {l : I → A}
local notation "𝓟" => (fun i => law (r i))

namespace Graph
variable (G : Graph I A Ω E) [Fintype E]
    (l) (i : I) (t : I → A → Ω) (x : A → Ω)
local notation "F₀" => G.score l
local notation "P₀" => G.pinned i

omit [Fintype I] [Fintype A] in
theorem tilt {p W : Ω → ℝ} {C : ℝ} {hit : Ω → Prop}
    (hp : ∀ y, 0 ≤ p y) (hs : ∑ y, p y = 1) (hw : ∀ y, 0 ≤ W y)
    (hc : 0 ≤ C) (hb : q ≤ 1/2) (ht : ∑ y, p y * (if hit y then 1 else 0) ≤ q)
    (he : ∀ x y, ¬hit y → W x ≤ C * W y) :
    (∑ y, p y * (if hit y then W y else 0)) ≤ 2*C*q*(∑ y, p y * W y) := by
  let H := ∑ y, p y * W y
  have hn : 0 ≤ H := sum_nonneg fun y _ => mul_nonneg (hp y) (hw y)
  have hu (x : Ω) : W x ≤ 2*C*H := by
    have hh : (1-(∑ y, p y * (if hit y then 1 else 0)))*W x ≤ C*H := by
      conv_lhs => lhs; lhs; rw [← hs]
      rw [← sum_sub_distrib,sum_mul]
      unfold H
      rw [mul_sum]
      refine sum_le_sum fun y _ => ?_
      split
      · rw [mul_one,sub_self,zero_mul]
        exact mul_nonneg hc (mul_nonneg (hp y) (hw y))
      rename_i h
      rw [mul_zero,sub_zero,mul_left_comm C]
      exact mul_le_mul_of_nonneg_left (he x y h) (hp y)
    linarith only [hh,mul_le_mul_of_nonneg_right (ht.trans hb) (hw x)]
  rw [mul_right_comm _ q]
  apply le_trans _ (mul_le_mul_of_nonneg_left ht
    (show 0 ≤ 2*C*H from by positivity))
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  split
  · rw [mul_one,mul_comm (2*C*H)]
    exact mul_le_mul_of_nonneg_left (hu y) (hp y)
  simp

variable {B : (I → Ω) → ℝ} {C : ℝ}
local notation "U₀" => (fun t => G.score l t * B (take l t))

omit [Fintype I] in
theorem tilted_rate (hr : ∀ i, Dice (r i)) (h : G.risky r i q)
    (h₀ : q ≤ 1/2) (hc : 0 ≤ C) (hn : ∀ f, 0 ≤ B f)
    (he : ∀ f f', G.factor l f ≠ 0 → G.factor l f' ≠ 0 →
      (∀ b, b ≠ i → f b = f' b) → B f ≤ C * B f') :
    refresh 𝓟 i (test U₀ P₀) t ≤ 2*C*q*refresh 𝓟 i U₀ t := by
  refine tilt (W := fun y => U₀ (update t i y)) (hit := fun y => P₀ (update t i y))
    (hr i).nonneg (hr i).total (fun y => mul_nonneg (G.score_nn ..) (hn _)) hc h₀ (h t) ?_
  intro a b hb
  dsimp only
  have hk := G.score_le l i t a
  rw [← G.score_free l i t b hb] at hk
  by_cases ha : F₀ (update t i a) = 0
  · rw [ha,zero_mul]
    exact mul_nonneg hc (mul_nonneg (G.score_nn ..) (hn _))
  rw [mul_left_comm C]
  apply mul_le_mul hk _ (hn _) (G.score_nn ..)
  exact he _ _ ha ((lt_of_lt_of_le (lt_of_le_of_ne (G.score_nn ..) (Ne.symm ha)) hk).ne')
    (fun j hj => by simp only [take,update_of_ne hj])

end Graph
end AH.Roll
