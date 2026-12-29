module

public import Pairing.HazeApart
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The support of a mixed difference in an order refining distance -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre
open Function Label Roll QXY.Ray Veil

variable {C E J Ω : Type} [Fintype C] [Fintype E] [Fintype J]
  {u v : E → C} {p : Bool → C} {η Z q δ c H a : ℝ} {k l : ℕ}
  {d : C → C → ℕ} {μ : Mean Ω}

namespace Deck
variable (M : Deck u v p η)

structure Layout (M : Deck u v p η) (d : C → C → ℕ) (k : ℕ) where
  origin : M.I → C
  metric : Veil.Measure d
  reach : ∀ i x, M.G i x → d (origin i) x ≤ k
  order : ∀ i j j', M.dist i j < M.dist i j' →
    d (origin i) (origin j) ≤ d (origin i) (origin j')

namespace Layout
variable {M} (L : M.Layout d k)

def span (e : M.I × M.I) := d (L.origin e.1) (L.origin e.2) + k

omit [Fintype C] in
theorem inside {i : M.I} {e : M.I × M.I} (hi : i ∈ carrier M.o M.dist e) :
    d (L.origin e.1) (L.origin i) ≤ d (L.origin e.1) (L.origin e.2) := by
  rcases mem_insert.mp hi with rfl|hi
  · rw [L.metric.self]; exact Nat.zero_le _
  rcases mem_insert.mp hi with rfl|hi
  · exact le_rfl
  exact L.order _ _ _ (mem_filter.mp hi).2

omit [Fintype C] in
theorem seen {e : M.I × M.I} {x : C} (h : M.visible e x) :
    d (L.origin e.1) x ≤ L.span e := by
  obtain ⟨i,hi,hg⟩ := h
  exact (L.metric.tri _ (L.origin i) _).trans (Nat.add_le_add (L.inside hi) (L.reach _ _ hg))

omit [Fintype C] in
theorem close (e : M.I × M.I) (x y : C) (hx : M.visible e x) (hy : M.visible e y) :
    d x y ≤ 2*(L.span e + 1) := by
  refine (L.metric.tri x (L.origin e.1) y).trans ?_
  rw [L.metric.symm x _]
  have := L.seen hx
  have := L.seen hy
  omega

end Layout
end Deck
end AH.Fibre
