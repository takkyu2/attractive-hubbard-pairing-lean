module

public import Pairing.HazeMap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Contact tests use only bounded neighborhoods of any visible pair of cells -/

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

namespace Layout
variable {M} (L : M.Layout d k) {N b : ℕ}

omit [Fintype C] in
theorem close_names (hl : L.Links) (i j : M.I) (e : M.R)
    (hi : M.g.incident i e) (hj : M.g.incident j e) :
    d (L.origin i) (L.origin j) ≤ k := by
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · rw [L.metric.self]; omega
  · exact hl.close e
  · rw [L.metric.symm]; exact hl.close e
  rw [L.metric.self]; omega

omit [Fintype C] in
theorem close_contacts (hl : L.Links) (i j : M.I) (x y : C) (e : M.R)
    (hx : M.G i x) (hy : M.G j y) (hi : M.g.incident i e) (hj : M.g.incident j e) :
    d x y ≤ 2*(2*k+1) := by
  have ha := L.close_names hl i j e hi hj
  have hb := L.metric.tri x (L.origin i) y
  have hc := L.metric.tri (L.origin i) (L.origin j) y
  rw [L.metric.symm x (L.origin i)] at hb
  have hd := L.reach _ _ hx
  have he := L.reach _ _ hy
  omega

end Layout
end Deck
end AH.Fibre
