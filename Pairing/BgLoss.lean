module

public import Pairing.BgSparse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Adding an arbitrary subset of concrete paths to the background -/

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
def edges (G : Graph I A X E) (i : I) := univ.filter (G.incident i)
omit [Fintype I] [Fintype A]

omit [Fintype X] in
theorem union (hi : i ∉ D.fixed) (hw : 0 ≤ W i y x) :
    W i y x ≤ D.row G W i y x +
      ∑ e ∈ edges G i, if D.item G i y x e ≠ 1 then W i y x else 0 := by
  by_cases hh : ∀ e, D.item G i y x e = 1
  · simp [row,matchesRow,hi,hh]
  obtain ⟨e,he⟩ := not_forall.mp hh
  have hf : e ∈ edges G i := mem_filter.mpr ⟨mem_univ _,Classical.byContradiction
    (fun h => he (D.remote h))⟩
  refine le_add_of_nonneg_of_le (D.row_nn _ hw) ?_
  have hb := single_le_sum
    (f := fun e => if D.item G i y x e ≠ 1 then W i y x else 0)
    (fun _ _ => by split <;> [exact hw; exact le_rfl]) hf
  simpa only [ite_eq_left he] using hb

theorem lower (hi : i ∉ D.fixed) (hw : ∀ x, 0 ≤ W i y x)
    (hs : Sparse G W t) (ht : 0 ≤ t y) :
    (∑ x, W i y x) ≤ (∑ x, D.row G W i y x) + (edges G i).card * t y := by
  refine le_trans (sum_le_sum fun x _ => D.union (G := G) hi (hw x)) ?_
  rw [sum_add_distrib,sum_comm (s := univ) (t := edges G i)]
  exact add_le_add le_rfl ((sum_le_sum (g := fun _ => t y)
    fun e _ => D.loss hs ht i e).trans_eq (by rw [sum_const,nsmul_eq_mul]))

end Background
end AH.Roll
