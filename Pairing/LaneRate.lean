module

public import Pairing.RollSample
public import Pairing.FibreActual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One extra factor at a broken name, independent of its label or destination -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray

variable {I Y X R C E J : Type} [Fintype I] [Fintype Y] [Fintype X] [Fintype R]
    [Fintype C] [Fintype E] {u v : E → C} {p : Bool → C} {d : Y → C}
    {W : I → Pick Y → X → ℝ} {G : I → C → Prop} {g : Graph I (Pick Y) X R}
    {V : (I → Pick Y) → (I → X) → Finset I → ℝ}
    {B D k N : ℕ} {b a q c η ξ ε : ℝ} {r : I ≃ Y} {w : I → Option Bool}

def factor (b : ℝ) (s : Option Bool) := if s = none then 1 else b

def amount (W : I → Pick Y → X → ℝ) (b : ℝ) (i : I) (y : Y) (s : Option Bool) :=
  factor b s * ∑ x, W i ⟨y,s⟩ x

theorem closed (I : Type) [Fintype I] (b : ℝ) :
    (∏ i, factor b (shut I i)) = 1 := by simp [factor,shut]

theorem opened (b : ℝ) (i : I) (z : Bool) :
    (∏ j, factor b (cut i z j)) = b := by
  rw [prod_eq_single i]
  · simp [factor,cut]
  · intro j _ h
    simp [factor,cut,Ne.symm h]
  simp

omit [Fintype Y] in
theorem separate (W : I → Pick Y → X → ℝ) (b : ℝ) (r : I ≃ Y) (w : I → Option Bool) :
    raw (amount W b) w r = (∏ i, factor b (w i)) * ∏ i, ∑ x, W i (line r w i) x := by
  simp only [raw,amount,line,prod_mul_distrib]

omit [Fintype I] [Fintype Y] in
theorem amount_nn (hb : 0 ≤ b) (hw : ∀ i y x, 0 ≤ W i y x)
    (i : I) (y : Y) (s : Option Bool) : 0 ≤ amount W b i y s :=
  mul_nonneg (by unfold factor; split <;> positivity) (sum_nonneg fun _ _ => hw _ _ _)

omit [Fintype I] [Fintype Y] in
theorem amount_ne (hb : 0 < b) {i : I} {y : Y} {s : Option Bool} :
    amount W b i y s ≠ 0 ↔ (∑ x, W i ⟨y,s⟩ x) ≠ 0 := by
  have ht : factor b s ≠ 0 := by unfold factor; split <;> positivity
  rw [amount,mul_ne_zero_iff]
  exact ⟨And.right,fun h => ⟨ht,h⟩⟩

end AH.Fibre.Lane
