module

public import Pairing.ExamAlbum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # No multiplicity loss on the cut side when keeping only exterior data with a closed realization -/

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

private theorem book {I R X K : Type} [Fintype I] [Fintype R] [Fintype X] [Fintype K]
    (W : K → I → R → X → ℝ) (F : I → R → X → ℝ) {p : ℝ}
    (hp : 0 ≤ p) (he : ∀ i r x, ∑ j, W j i r x ≤ F i r x) :
    ∑ j, p * ∑ i, ∑ r, ∑ x, W j i r x * 1 ≤ p * ∑ i, ∑ r, ∑ x, F i r x := by
  simp only [mul_one,← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hp
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun r _ => ?_
  rw [sum_comm]
  exact sum_le_sum fun x _ => he _ _ _

theorem open_le (z : Bool) : T.sheet.openMass z ≤ A.opened z := by
  rw [Sheet.openMass,Fintype.sum_sigma,Album.opened]
  refine sum_le_sum fun j _ => ?_
  let W (k : (A.P j).Key b c) (i : (A.L j).I) (r : (A.L j).Perm) (f : (A.L j).Paths) :=
    ((A.P j).data (T.ready j) (T.approx j) k).cellWeight r (cut i z) f
  exact book W (fun i r f => (A.P j).paid r (cut i z) f) (A.nn _)
    fun i r f => (A.P j).take_open (T.ready j) (T.approx j) r f i z

end Fits
end Album
end AH.Fibre.Lane
