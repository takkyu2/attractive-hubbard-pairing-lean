module

public import Pairing.SocketTerms
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Price increment from the edges leading to previously placed names -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray GibbsTrace Wick Wick.Clock


variable {I Y Z σ Ω X : Type} {l l' : I → Pick Y} {r r' : I ≃ Y}
  {w w' : I → Option Bool} {i j : I} {S T : Finset I}

namespace Socket
variable (A : Socket I Y σ)

variable {R : Type} [Fintype R]
  (W : I → Pick Y → X → ℝ) (G : Graph I (Pick Y) X R)
  (M : (I → Pick Y) → (I → X) → Finset I → SqR σ)
  {f f' : I → X}

def joined (G : Graph I (Pick Y) X R) (i : I) (S : Finset I) :=
  univ.filter fun e => (G.left e = i ∧ G.right e ∈ S) ∨ (G.right e = i ∧ G.left e ∈ S)

theorem inner_insert (i : I) (S : Finset I) :
    inner G (insert i S) = joined G i S ∪ inner G S := by
  ext e
  have hn := G.distinct e
  simp only [inner,joined,mem_filter,mem_insert,mem_union,mem_univ,true_and]
  grind

theorem price_step (hi : i ∉ S) :
    Roll.change (price W G l f) i S = Real.log (W i (l i) (f i)) +
      ∑ e ∈ joined G i S, Real.log (G.value l f e) := by
  have h : Disjoint (joined G i S) (inner G S) := by
    apply disjoint_left.mpr
    intro e he hs
    simp only [joined,inner,mem_filter] at he hs
    rcases he.2 with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact hi hs.2.1
    exact hi hs.2.2
  rw [Roll.change,price,price,inner_insert,sum_union h,sum_insert hi]
  ring

def separate (G : Graph I (Pick Y) X R) (i j : I) :=
  ∀ e, (G.left e = i → G.right e ≠ j) ∧ (G.right e = i → G.left e ≠ j)

theorem price_far (hi : i ∉ S) (hne : i ≠ j) (h : separate G i j) :
    Roll.change (Roll.change (price W G l f) i) j S = 0 := by
  have hx : joined G i (insert j S) = joined G i S := by
    ext e
    have he := h e
    simp only [joined,mem_filter,mem_insert]
    tauto
  rw [Roll.change,price_step W G (show i ∉ insert j S by simp [hi,hne]),price_step W G hi,
    hx,sub_self]

end Socket
end AH.Fibre.Lane
