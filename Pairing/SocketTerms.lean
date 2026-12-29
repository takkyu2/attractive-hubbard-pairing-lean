module

public import Pairing.SocketReach
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The log density removed from a feasible partial placement -/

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

def inner (G : Graph I (Pick Y) X R) (S : Finset I) :=
  univ.filter fun e => G.left e ∈ S ∧ G.right e ∈ S

def price (l : I → Pick Y) (f : I → X) (S : Finset I) :=
  ∑ i ∈ S, Real.log (W i (l i) (f i)) + ∑ e ∈ inner G S, Real.log (G.value l f e)

theorem local_price : Graph.localTo (price W G) := by
  intro l l' f f' S h
  unfold price
  refine congrArg₂ (·+·) (sum_congr rfl ?_) (sum_congr rfl ?_)
  · exact fun i hi => by rw [(h i hi).1,(h i hi).2]
  intro e he
  obtain ⟨hl,hr⟩ := (mem_filter.mp he).2
  obtain ⟨ha,hb⟩ := h _ hl
  obtain ⟨hc,hd⟩ := h _ hr
  rw [Graph.value,Graph.value,ha,hb,hc,hd]

theorem zero_price (l : I → Pick Y) (f : I → X) : price W G l f ∅ = 0 := by
  simp [price,inner]

variable [Fintype I]
theorem full_price (hw : ∀ i, 0 ≤ W i (l i) (f i))
    (hi : Background.inside G W l f univ) :
    Real.exp (price W G l f univ) = (∏ i, W i (l i) (f i)) * G.factor l f := by
  have he : inner G univ = univ := by simp [inner]
  rw [price,he,Real.exp_add,Real.exp_sum,Real.exp_sum]
  refine congrArg₂ (·*·) (prod_congr rfl ?_) (prod_congr rfl ?_)
  · exact fun i h => Real.exp_log (lt_of_le_of_ne (hw i) (Ne.symm (hi.1 i h)))
  exact fun e _ => Real.exp_log (lt_of_le_of_ne (G.range _ _ _ _ _).1
    (Ne.symm (hi.2 e (mem_univ _) (mem_univ _))))

end Socket
end AH.Fibre.Lane
