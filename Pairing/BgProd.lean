module

public import Pairing.BgRows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact product identity including edges with both rows already fixed -/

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

omit [Fintype A] [Fintype X]

omit [Fintype E] in
theorem split_one (G : Graph I A X E) (ha : D.agrees l f) (e : E) :
    (∏ i, D.item G i (l i) (f i) e) * (D.graph G).value l f e = G.value l f e := by
  by_cases hr : G.right e ∈ D.fixed
  · obtain ⟨hy,hx⟩ := ha _ hr
    simp [item,hr,graph,Graph.value,free,hy,hx]
  by_cases hl : G.left e ∈ D.fixed
  · obtain ⟨hy,hx⟩ := ha _ hl
    simp [item,hr,hl,graph,Graph.value,free,hy,hx]
  simp [item,hr,hl,graph,Graph.value,free]

theorem split_all (G : Graph I A X E) (W : I → A → X → ℝ) (l : I → A) (f : I → X) :
    (∏ i, D.row G W i (l i) (f i)) * (D.graph G).factor l f =
      if D.agrees l f then (∏ i, W i (l i) (f i)) * G.factor l f else 0 := by
  split
  · rename_i ha
    have he (i) := ha i
    simp only [row,he,ite_true,prod_mul_distrib,Graph.factor]
    rw [mul_assoc,prod_comm (f := fun i e => D.item G i (l i) (f i) e),
      ← prod_mul_distrib]
    exact congrArg ((∏ i, W i (l i) (f i)) * ·) (prod_congr rfl fun e _ => D.split_one G ha e)
  rename_i ha
  have hh : (∏ i, D.row G W i (l i) (f i)) = 0 := by
    by_contra hn
    exact ha fun i => (D.live (G := G) (W := W) (i := i) (y := l i) (x := f i)
      (fun h => hn (prod_eq_zero (mem_univ i) h))).1
  rw [hh,zero_mul]

end Background
end AH.Roll
