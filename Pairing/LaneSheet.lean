module

public import Pairing.LaneActual
public import Pairing.HazePair
public import Pairing.HazeWind
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A single original ensemble for the two comparisons and the score observable -/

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

structure Sheet (u v : E → C) (p : Bool → C) (b η : ℝ) (J : Type) where
  L : J → Data u v p b η
  price : J → ℝ
  nn : ∀ j, 0 ≤ price j

namespace Sheet
variable [Fintype J] (S : Sheet u v p b η J)

def mix : Mix u v p η J := ⟨fun j => (S.L j).deck,S.price,S.nn⟩

abbrev Field := ∀ j, (S.L j).Perm → (S.L j).Paths → ℝ

def sum (F : S.Field) := ∑ j, S.price j * ∑ r, (S.L j).paths r (shut _) (F j r)
def closedMass := S.sum (fun _ _ _ => 1)
def openMass (z : Bool) :=
  ∑ j, S.price j * ∑ i, ∑ r, (S.L j).paths r (cut i z) (fun _ => 1)

omit [Fintype C] in
theorem sums (F : S.Field) : S.mix.realSum F = S.sum F :=
  sum_congr rfl fun j _ => congrArg (S.price j * ·)
    (sum_congr rfl fun r _ => (S.L j).actual_closed r (F j r))

omit [Fintype C] in
theorem mass : S.mix.mass = S.closedMass := S.sums _

omit [Fintype C] in
theorem opening (z : Bool) : S.mix.cutSum z = b * S.openMass z := by
  rw [Mix.cutSum,openMass,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_left_comm b]
  refine congrArg (S.price j * ·) ?_
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun r _ => (S.L j).actual_cut r i z _

end Sheet
end AH.Fibre.Lane
