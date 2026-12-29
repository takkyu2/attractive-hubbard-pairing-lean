module

public import Pairing.BgFees
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bounds and supports after recording part of a path assignment -/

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

omit [Fintype I] [Fintype A] [Fintype X]

theorem row_nn (G : Graph I A X E) (hw : 0 ≤ W i y x) : 0 ≤ D.row G W i y x := by
  unfold row
  split
  · exact mul_nonneg hw (prod_nonneg fun e _ => (D.bounds _ _ _ _ _).1)
  exact le_rfl

theorem row_le (G : Graph I A X E) (hw : 0 ≤ W i y x) : D.row G W i y x ≤ W i y x := by
  unfold row
  split
  · exact mul_le_of_le_one_right hw (prod_le_one₀ (fun e _ => (D.bounds _ _ _ _ _).1)
      (fun e _ => (D.bounds _ _ _ _ _).2))
  exact hw

theorem live (hh : D.row G W i y x ≠ 0) :
    D.matchesRow i y x ∧ W i y x ≠ 0 ∧ ∀ e, D.item G i y x e ≠ 0 := by
  by_cases hm : D.matchesRow i y x
  · rw [row,ite_eq_left hm,mul_ne_zero_iff] at hh
    exact ⟨hm,hh.1,fun e he => hh.2 (prod_eq_zero (mem_univ e) he)⟩
  exact (hh (ite_eq_right hm)).elim

theorem pair (hf : (D.graph G).factor l f ≠ 0) {e : E}
    (hi : D.row G W (G.left e) (l (G.left e)) (f (G.left e)) ≠ 0)
    (hj : D.row G W (G.right e) (l (G.right e)) (f (G.right e)) ≠ 0) :
    G.value l f e ≠ 0 := by
  by_cases hr : G.right e ∈ D.fixed
  · obtain ⟨hy,hx⟩ := (D.live hj).1 hr
    simpa only [Graph.value,item,hr,ite_true,hy,hx] using (D.live hi).2.2 e
  by_cases hl : G.left e ∈ D.fixed
  · obtain ⟨hy,hx⟩ := (D.live hi).1 hl
    simpa only [Graph.value,item,hr,hl,ite_false,true_and,ite_true,hy,hx] using (D.live hj).2.2 e
  have hc : (D.graph G).value l f e ≠ 0 := fun h => hf (prod_eq_zero (mem_univ e) h)
  simpa only [Graph.value,graph,ite_eq_left (show D.free G e from ⟨hl,hr⟩)] using hc

end Background
end AH.Roll
