module

public import Pairing.BgSparse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Clash bounds remain valid after neighbours become part of the background -/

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

namespace Background
variable (D : Background I A X) {e : E} {y y' : A} {x x' : X}
  {h : ℝ} {M : ℕ}

variable {t : A → ℝ}
omit [Fintype I] [Fintype A]

theorem stay (hw : ∀ i y x, 0 ≤ W i y x) (hs : Sparse G W t) :
    Sparse (D.graph G) (D.row G W) t := by
  intro e y y' he
  obtain ⟨hf,hm⟩ := D.menu he
  simp only [graph,ite_eq_left hf]
  constructor
  · intro x'
    refine le_trans (sum_le_sum fun x _ => ?_) ((hs _ _ _ hm).1 x')
    split
    · exact D.row_le G (hw _ _ _)
    exact le_rfl
  intro x
  refine le_trans (sum_le_sum fun x' _ => ?_) ((hs _ _ _ hm).2 x)
  split
  · exact D.row_le G (hw _ _ _)
  exact le_rfl

end Background
end AH.Roll
