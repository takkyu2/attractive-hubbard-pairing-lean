module

public import Pairing.LaneSheet
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Supported outcomes are exactly positive original trajectories -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray

variable {I Y X R C E J : Type} [Fintype I] [Fintype Y] [Fintype X] [Fintype R]
    [Fintype C] [Fintype E] {u v : E → C} {p : Bool → C} {d : Y → C}
    {W : I → Pick Y → X → ℝ} {G : I → C → Prop} {g : Graph I (Pick Y) X R}
    {V : (I → Pick Y) → (I → X) → Finset I → ℝ}
    {B D k N : ℕ} {b a q c η ξ ε : ℝ} {r : I ≃ Y} {w : I → Option Bool}

namespace Sheet
variable [Fintype J] (S : Sheet u v p b η J)

def cost (j : J) (r : (S.L j).Perm) (f : (S.L j).Paths) :=
  S.price j * (S.L j).cellWeight r (shut _) f

omit [Fintype C] [Fintype J] in
theorem live (j : J) (r : (S.L j).Perm) (f : (S.L j).Paths) :
    S.mix.live j r f ↔ S.cost j r f ≠ 0 := by
  let L := S.L j
  let l := line r (shut L.I)
  change (S.price j ≠ 0 ∧ raw (amount L.W b) (shut _) r ≠ 0 ∧
    Roll.law (fun i => Roll.draw (L.W i (l i))) f ≠ 0 ∧ L.g.factor l f ≠ 0) ↔
    S.price j * ((∏ i, L.W i (l i) (f i)) * L.g.tiltFactor L.V l f) ≠ 0
  have hh : ((∏ i, ∑ x, L.W i (l i) x) * Roll.law (fun i => Roll.draw (L.W i (l i))) f) =
      ∏ i, L.W i (l i) (f i) := pay_each L.nn _ _
  rw [separate,closed,one_mul,← hh,Graph.tiltFactor]
  simp only [mul_ne_zero_iff,and_assoc,l]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,(Real.exp_pos _).ne'⟩,
    fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩⟩

omit [Fintype C] in
theorem cost_sum (F : S.Field) :
    S.sum F = ∑ j, ∑ r, ∑ f, S.cost j r f * F j r f := by
  simp only [sum,Data.paths,cost,mul_sum,mul_assoc]

end Sheet
end AH.Fibre.Lane
