module

public import Pairing.ExamRare
public import Pairing.DyadicTests
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Spatial marks on a distance smaller than the one used to control the layout -/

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

variable {H : ℝ}

theorem marksFor {d : C → C → ℕ} (h : A.marks b c H d q) : T.sheet.marks H d q := by
  obtain ⟨P,d,hb,hf,hu⟩ := h
  apply T.sheet.certify (k := d) (fun j => P j.1) (fun j => hb j.1)
  · intro j r f z hc hs
    refine hf _ _ _ _ (T.live j r f hc).1 ?_
    unfold Sheet.short at hs
    rw [T.picked j r f hc] at hs
    exact hs
  intro U hp
  rw [T.mass]
  exact (T.sum (fun j r f => bit (∀ s ∈ U, P j r f s))).le.trans (hu U hp)

end Fits
end Album
end AH.Fibre.Lane
