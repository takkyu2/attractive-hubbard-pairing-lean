module

public import Pairing.SocketInj
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The unused rows and columns are fixed by the choices already placed -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray GibbsTrace Wick Wick.Clock


variable {I Y Z σ Ω X : Type} {l l' : I → Pick Y} {r r' : I ≃ Y}
  {w w' : I → Option Bool} {i j : I} {S T : Finset I}

namespace Socket
variable (A : Socket I Y σ)

variable [Fintype I]

theorem row_sub (h : ∀ i ∈ S, line r w i = line r' w' i) :
    Set.range (A.links (line r w) S).row ⊆ Set.range (A.links (line r' w') S).row := by
  rintro _ ⟨x,rfl⟩
  by_cases hx : x.val ∈ S
  · have h₀ := (uses hx).mp x.property
    rw [h _ hx] at h₀
    refine ⟨⟨x.val,(uses hx).mpr h₀⟩,?_⟩
    change A.up (line r' w') S x.val = A.up (line r w) S x.val
    rw [up,up,h _ hx]
  obtain ⟨j,hj⟩ := r'.surjective (r x.val)
  have hn : j ∉ S := by
    intro hs
    have hh : r j = r' j := congrArg Pick.y (h _ hs)
    exact hx (r.injective (hh.trans hj) ▸ hs)
  refine ⟨⟨j,.inl hn⟩,?_⟩
  change A.up (line r' w') S j = A.up (line r w) S x.val
  rw [up,up,ite_eq_right hn,ite_eq_right hx]
  exact congrArg A.late hj

theorem col_sub (h : ∀ i ∈ S, l i = l' i) :
    Set.range (A.links l S).col ⊆ Set.range (A.links l' S).col := by
  rintro _ ⟨x,rfl⟩
  by_cases hx : x.val ∈ S
  · have h₀ := (uses hx).mp x.property
    rw [h _ hx] at h₀
    refine ⟨⟨x.val,(uses hx).mpr h₀⟩,?_⟩
    change A.down l' S x.val = A.down l S x.val
    rw [down,down,h _ hx]
  refine ⟨⟨x.val,.inl hx⟩,?_⟩
  change A.down l' S x.val = A.down l S x.val
  rw [down,down,ite_eq_right hx,ite_eq_right hx]

variable [Fintype σ] [DecidableEq σ] {A}

theorem Distinct.exact (ha : A.Distinct) (hw : singly w) (hw' : singly w')
    (h : ∀ i ∈ S, line r w i = line r' w' i) (M : SqR σ) :
    (A.links (line r w) S).value M = (A.links (line r' w') S).value M := by
  have h' := fun i hi => (h i hi).symm
  exact Ends.pairs M (ha.up_inj hw _ _) (ha.up_inj hw' _ _) (ha.down_inj hw _ _)
    (ha.down_inj hw' _ _) (Set.Subset.antisymm (A.row_sub h) (A.row_sub h'))
    (Set.Subset.antisymm (A.col_sub h) (A.col_sub h'))

end Socket
end AH.Fibre.Lane
