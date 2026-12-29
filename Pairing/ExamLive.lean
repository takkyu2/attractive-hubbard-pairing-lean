module

public import Pairing.ExamAlbum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transfer the actual positive records and sets of revealed names -/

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

omit [Fintype J]
theorem live (j : A.Key b c) (r : (A.L j.1).Perm) (f : (A.L j.1).Paths)
    (hc : T.sheet.cost j r f ≠ 0) :
    A.cost j.1 r f ≠ 0 ∧
    ((A.P j.1).keep j.2).fixed = ((A.P j.1).pin b c (r,shut _,f)).fixed := by
  have hh := mul_ne_zero_iff.mp hc
  have ht := (A.P j.1).live (T.ready j.1) (T.approx j.1) r f (shut _)
    (j := j.2) (.inl rfl) hh.2
  refine ⟨mul_ne_zero hh.1 ?_,ht.2.2⟩
  rw [Frame.Tests.paid,ite_eq_left ht.2.1]
  exact ht.1

theorem picked (j : A.Key b c) (r : (A.L j.1).Perm) (f : (A.L j.1).Paths)
    (hc : T.sheet.cost j r f ≠ 0) :
    (T.sheet.L j).G = (A.L j.1).picked ((A.P j.1).pin b c (r,shut _,f)) := by
  change (A.L j.1).picked ((A.P j.1).keep j.2) = _
  unfold Frame.picked
  rw [(T.live j r f hc).2]

end Fits
end Album
end AH.Fibre.Lane
