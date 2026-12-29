module

public import Pairing.RollPartial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Normalization of candidate measures, including zero rows -/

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

variable [Nonempty X] {p : X → ℝ} {q : ℝ}

def draw (p : X → ℝ) (x : X) :=
  if (∑ y, p y) = 0 then if x = Classical.choice (inferInstance : Nonempty X) then (1:ℝ) else 0
  else p x / (∑ y, p y)

theorem draw_nn (h : ∀ x, 0 ≤ p x) (x : X) : 0 ≤ draw p x := by
  unfold draw
  split_ifs <;> first | exact zero_le_one | exact le_rfl |
    exact div_nonneg (h _) (sum_nonneg fun _ _ => h _)

theorem drawn (p : X → ℝ) : ∑ x, draw p x = 1 := by
  by_cases hh : (∑ y, p y) = 0
  · simp [draw,hh]
  simp only [draw,ite_eq_right hh,div_eq_mul_inv,← sum_mul,mul_inv_cancel₀ hh]

theorem weight_draw (h : ∀ x, 0 ≤ p x) (x : X) :
    (∑ y, p y) * draw p x = p x := by
  by_cases he : (∑ y, p y) = 0
  · have hh : p x ≤ ∑ y, p y := single_le_sum (fun y _ => h y) (mem_univ x)
    rw [he,zero_mul]
    exact le_antisymm (h x) (hh.trans he.le)
  rw [draw,ite_eq_right he,mul_div_cancel₀ _ he]

theorem event_draw (h : ∀ x, 0 ≤ p x) (hp : (∑ y, p y) ≠ 0) (P : X → Prop) [DecidablePred P]
    (he : (∑ x, if P x then p x else 0) ≤ q * ∑ y, p y) :
    (∑ x, if P x then draw p x else 0) ≤ q := by
  have hh : 0 < ∑ y, p y := lt_of_le_of_ne (sum_nonneg fun _ _ => h _) (Ne.symm hp)
  apply le_of_mul_le_mul_left _ hh
  rw [mul_sum,mul_comm _ q]
  simpa only [mul_ite,weight_draw h,mul_zero] using he

omit [Fintype I] [Fintype A] in
theorem normalized (h : ∀ i a x, 0 ≤ W i a x) (i : I) :
    Dice (fun a => draw (W i a)) :=
  ⟨fun _ => draw_nn (h i _),fun _ => drawn _⟩

end AH.Roll
