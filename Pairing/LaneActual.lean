module

public import Pairing.LaneWeights
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Lifting the label comparison back to unnormalized interacting path weights -/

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

namespace Data
variable (L : Data u v p b η)

abbrev Perm := L.I ≃ L.Y
abbrev Paths := L.I → L.X

def cellWeight (r : L.Perm) (w : L.I → Option Bool) (f : L.Paths) :=
  (∏ i, L.W i (line r w i) (f i)) * L.g.tiltFactor L.V (line r w) f

def paths (r : L.Perm) (w : L.I → Option Bool) (F : L.Paths → ℝ) :=
  ∑ f, L.cellWeight r w f * F f

omit [Fintype C] in
theorem actual (r : L.Perm) (w : L.I → Option Bool) (F : L.Paths → ℝ) :
    L.deck.actual r w F = (∏ i, factor b (w i)) * L.paths r w F := by
  change raw (amount L.W b) w r * mean (fun i => Roll.draw (L.W i (line r w i)))
    (fun f => L.g.tiltFactor (Roll.supported L.W L.V) (line r w) f * F f) = _
  rw [separate,mul_assoc,Roll.integrate L.nn]
  simp only [mean,Roll.law,paths,cellWeight,mul_assoc]

omit [Fintype C] in
theorem actual_closed (r : L.Perm) (F : L.Paths → ℝ) :
    L.deck.actual r (shut _) F = L.paths r (shut _) F := by
  exact (L.actual r (shut _) F).trans (by rw [closed,one_mul])

omit [Fintype C] in
theorem actual_cut (r : L.Perm) (i : L.I) (z : Bool) (F : L.Paths → ℝ) :
    L.deck.actual r (cut i z) F = b * L.paths r (cut i z) F := by
  exact (L.actual r (cut i z) F).trans (by rw [opened])

end Data
end AH.Fibre.Lane
