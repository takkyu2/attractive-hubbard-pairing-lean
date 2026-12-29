module

public import Pairing.TollGraph
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Path tests and marginal loss suffice for both orientations of every edge -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray GibbsTrace Wick Wick.Clock


variable {I Y Z σ Ω X : Type} {l l' : I → Pick Y} {r r' : I ≃ Y}
  {w w' : I → Option Bool} {i j : I} {S T : Finset I}

namespace Tolls
variable (D : Tolls I Y X) {f : I → X} {a b : Pick Y} {x y : X}
local notation "ℓ" => line r w
variable [Fintype I] [Fintype Y]
local notation "G₀" => D.graph

theorem options (e : D.Edge) :
    (a,b) ∈ (G₀).menu e ↔ D.terms ((G₀).left e) ((G₀).right e) a b := by
  simp [graph]

theorem reach_le (e : D.Edge) :
    D.range ((G₀).left e) ((G₀).right e) ≤ D.reach := e.property.2

variable [Fintype X] {t : Pick Y → ℝ}

def small (t : Pick Y → ℝ) :=
  ∀ i j, i ≠ j → D.range i j ≤ D.reach → ∀ a b, D.terms i j a b →
    ∀ y, D.W j b y ≠ 0 →
      (∑ x, if ¬(D.clear i j x y ∧ D.cost i j x y = 0) then D.W i a x else 0) ≤ t a

omit [Fintype I] [Fintype Y] in
theorem marginal (hs : D.small t) (ht : ∀ a, 0 ≤ t a) (hne : i ≠ j)
    (hr : D.range i j ≤ D.reach) (hm : D.terms i j a b) (y : X) :
    (∑ x, if D.fee i j a b x y ≠ 1 then D.W i a x else 0) ≤ t a := by
  by_cases hy : D.W j b y = 0
  · simpa [fee,hy] using ht a
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (hs i j hne hr a b hm y hy)
  intro x _
  by_cases hx : D.W i a x = 0
  · simp [hx]
  by_cases hc : D.clear i j x y
  · simp [fee,hc,hx,hy,hm.1]
  simp [fee,hc,hx,hy,hm.1]

theorem sparse (hs : D.small t) (ht : ∀ a, 0 ≤ t a) :
    Background.Sparse G₀ D.W t := by
  intro e a b he
  have hm := (D.options e).mp he
  have hn := (G₀).distinct e
  have hr := D.reach_le e
  refine ⟨D.marginal hs ht hn hr hm,?_⟩
  intro x
  rw [D.symm] at hr
  refine le_trans (le_of_eq (sum_congr rfl ?_))
    (D.marginal hs ht hn.symm hr (a := b) (b := a) ⟨hm.1.swap,hm.2.2,hm.2.1⟩ x)
  intro y _
  rw [D.fee_flip]
  rfl

end Tolls
end AH.Fibre.Lane
