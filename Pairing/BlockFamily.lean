module

public import Pairing.BlockSum
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Summing over a finite family of discrete laws -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace AH.Tensor
open Function QXY.Ray


variable {I E Ω : Type} [Fintype E] {p : E → Ω → ℝ}
  {f g : (E → Ω) → ℝ} {S T : Finset E} {a b : ℝ}

omit [Fintype E] in
theorem family (U : Finset I) (F : I → Ω → ℝ) (w : I → ℝ)
    (h : ∀ i ∈ U, HasSum (F i) (w i)) :
    HasSum (fun x => ∑ i ∈ U, F i x) (∑ i ∈ U, w i) := by
  induction U using Finset.induction_on with
  | empty => simp only [sum_empty]; exact hasSum_zero
  | @insert i U hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

def isDefect (r s : E → ℝ) (T : Finset E) := (∏ e ∈ T, r e) * ∏ e ∈ Tᶜ, s e

theorem expand (r s : E → ℝ) : ∑ T, isDefect r s T = ∏ e, (r e + s e) :=
  (Fintype.prod_add r s).symm

end AH.Tensor
