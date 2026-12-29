module

public import Pairing.Socket
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Both families of imposed indices are injective -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray GibbsTrace Wick Wick.Clock


variable {I Y Z σ Ω X : Type} {l l' : I → Pick Y} {r r' : I ≃ Y}
  {w w' : I → Option Bool} {i j : I} {S T : Finset I}

namespace Socket
variable (A : Socket I Y σ)

variable {A} [Fintype I]

theorem Distinct.up_inj (h : A.Distinct) (hw : singly w)
    (r : I ≃ Y) (S : Finset I) : Injective (A.links (line r w) S).row := by
  intro x y he
  apply Subtype.ext
  change A.up (line r w) S x.val = A.up (line r w) S y.val at he
  rw [up,up] at he
  by_cases hx : x.val ∈ S
  · rw [ite_eq_left hx] at he
    by_cases hy : y.val ∈ S
    · exact singly.unique hw ((uses hx).mp x.property) ((uses hy).mp y.property)
    rw [ite_eq_right hy] at he
    exact (h.back _ _ he.symm).elim
  rw [ite_eq_right hx] at he
  by_cases hy : y.val ∈ S
  · rw [ite_eq_left hy] at he
    exact (h.back _ _ he).elim
  rw [ite_eq_right hy] at he
  exact r.injective (h.right he)

theorem Distinct.down_inj (h : A.Distinct) (hw : singly w)
    (r : I ≃ Y) (S : Finset I) : Injective (A.links (line r w) S).col := by
  intro x y he
  apply Subtype.ext
  change A.down (line r w) S x.val = A.down (line r w) S y.val at he
  rw [down,down] at he
  by_cases hx : x.val ∈ S
  · rw [ite_eq_left hx] at he
    by_cases hy : y.val ∈ S
    · exact singly.unique hw ((uses hx).mp x.property) ((uses hy).mp y.property)
    rw [ite_eq_right hy] at he
    exact (h.front _ _ he.symm).elim
  rw [ite_eq_right hx] at he
  by_cases hy : y.val ∈ S
  · rw [ite_eq_left hy] at he
    exact (h.front _ _ he).elim
  rw [ite_eq_right hy] at he
  exact h.left he

end Socket
end AH.Fibre.Lane
