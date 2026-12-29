module

public import Pairing.ExamAlbum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact recovery of all observables on the successful closed trajectories -/

@[expose] public section
noncomputable section
open Classical Finset
namespace AH.Fibre.Lane
open Function Label Roll QXY.Ray

variable {C E J : Type} [Fintype C] [Fintype E] {u v : E → C} {p : Bool → C}
    {ρ : C → C → ℕ} {B D k N : ℕ} {b a q c η ξ ε : ℝ}
open Veil Deck.Layout

namespace Album
variable [Fintype J] (A : Album C J)

namespace Fits
variable {A} (T : A.Fits u v p ρ B k N D b a c ξ)

private theorem sweep {R X K : Type} [Fintype R] [Fintype X] [Fintype K]
    (W : K → R → X → ℝ) (F : R → X → ℝ) (p : ℝ) :
    ∑ j, ∑ r, ∑ x, p * W j r x * F r x =
      ∑ r, ∑ x, p * (∑ j, W j r x) * F r x := by
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  simp only [mul_sum,sum_mul]

abbrev lift (F : A.Field) : T.sheet.Field := fun j => F j.1

theorem sum (F : A.Field) : T.sheet.sum (T.lift F) = A.sum F := by
  rw [Sheet.cost_sum,Fintype.sum_sigma,Album.sum]
  refine sum_congr rfl fun j _ => ?_
  let W (k : (A.P j).Key b c) (r : (A.L j).Perm) (f : (A.L j).Paths) :=
    ((A.P j).data (T.ready j) (T.approx j) k).cellWeight r (shut _) f
  refine (sweep W (F j) (A.price j)).trans ?_
  refine sum_congr rfl fun r _ => sum_congr rfl fun f _ => ?_
  have he : (∑ k, W k r f) = (A.P j).paid r (shut _) f :=
    (A.P j).take_closed (T.ready j) (T.approx j) _ _
  rw [he,cost]

theorem mass : T.sheet.closedMass = A.mass := T.sum (fun _ _ _ => 1)

end Fits
end Album
end AH.Fibre.Lane
