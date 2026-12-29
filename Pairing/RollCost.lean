module

public import Pairing.RollPin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Control of a whole menu when a single candidate row is refreshed -/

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
local notation "K₀" => G.outer i l t
local notation "P₀" => G.pinned i

def risky (r : I → A → Ω → ℝ) (i : I) (q : ℝ) :=
  ∀ t, mean (r i) (fun x => if G.pinned i (update t i x) then 1 else 0) ≤ q

omit [Fintype I]
theorem small_pin (hr : ∀ i, Dice (r i)) (h : G.risky r i q) :
    refresh 𝓟 i (test F₀ P₀) t ≤ q*K₀ := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (h t) (G.outer_nn l i t))
  rw [refresh,mean,sum_mul]
  apply sum_le_sum
  intro y _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ((hr i).nonneg y)
  unfold test
  split
  · rw [one_mul]; exact G.score_le l i t y
  rw [zero_mul]

theorem big_score (hr : ∀ i, Dice (r i)) (h : G.risky r i q) :
    (1-q)*K₀ ≤ refresh 𝓟 i F₀ t := by
  let m₀ := fun x => if P₀ (update t i x) then (1:ℝ) else 0
  have he : mean (r i) (fun x => 1-m₀ x) = 1-mean (r i) m₀ := by
    simp only [mean,mul_sub,sum_sub_distrib,mul_one,(hr i).total]
  apply le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left (h t) 1)
    (G.outer_nn l i t))
  rw [← he,mean,refresh,sum_mul]
  refine sum_le_sum fun y _ => ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ((hr i).nonneg y)
  unfold m₀
  split
  · rw [sub_self,zero_mul]; exact G.score_nn l _
  rename_i hy
  rw [sub_zero,one_mul,G.score_free l i t y hy]

theorem rate (hr : ∀ i, Dice (r i)) (h : G.risky r i q) (hq : 0 ≤ q) (h₀ : q ≤ 1/2) :
    refresh 𝓟 i (test F₀ P₀) t ≤ 2*q*refresh 𝓟 i F₀ t := by
  apply (G.small_pin l i t hr h).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (G.big_score l i t hr h) (by linarith))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (G.outer_nn l i t)

end Graph
end AH.Roll
